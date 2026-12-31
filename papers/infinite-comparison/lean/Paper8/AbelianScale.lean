import Paper8.AbelianBox
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod

/-! §6.4. Clear all matrix denominators at once. The scale used to
clear the finite input set is separate and can depend on that set. -/

open Finset
open scoped Classical
noncomputable section
namespace Paper8.Abelian

theorem clear {ι : Type} [Fintype ι] (x : ι → ℚ) :
    ∃ d : ℤ, 0 < d ∧ ∃ n : ι → ℤ, ∀ i, d * x i = (n i : ℚ) := by
  let f (i : ι) : ℤ := (x i).den
  let d := ∏ i, f i
  have hd : 0 < d := prod_pos fun i _ => by unfold f; exact_mod_cast (x i).den_pos
  choose k hk using fun i => (dvd_prod_of_mem f (mem_univ i) : f i ∣ d)
  refine ⟨d,hd,fun i => (x i).num * k i,fun i => ?_⟩
  unfold d
  rw [hk i,Int.cast_mul,Int.cast_mul,← Rat.mul_den_eq_num]
  simp only [f, Int.cast_natCast]
  ring

variable {κ ι : Type} [Fintype κ] [Fintype ι]

private theorem sum_bound (w : κ → ℤ) {v : κ → ℤ} {R : ℤ}
    (hv : ∀ i, |v i| ≤ R) :
    |∑ i, w i * v i| ≤ (∑ i, |w i|) * R := by
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)

private theorem row_bound (w : ι → κ → κ → ℤ) :
    ∃ M : ℤ, 0 ≤ M ∧ ∀ i j, (∑ k, |w i j k|) ≤ M := by
  let n (p : ι × κ) := ∑ k, |w p.1 p.2 k|
  have nn (p : ι × κ) (_ : p ∈ univ) : 0 ≤ n p := sum_nonneg fun _ _ => abs_nonneg _
  exact ⟨∑ p, n p,sum_nonneg nn,fun i j => single_le_sum nn (mem_univ (i,j))⟩

private theorem bound_three {a b d M R n : ℤ} (ha : |a| ≤ R) (hb : |b| ≤ R)
    (hd : 0 < d) (hM : 0 ≤ M) (hR : 0 < R) (hn : |n| ≤ M * R) :
    |d * (a - b) + n| ≤ (M + 2) * (d*R) := by
  have aux : M * R ≤ M * (d * R) := by
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hR.le (by omega)) hM
  have hl : |a - b| ≤ R + R := by
    rw [abs_le] at ha hb ⊢
    omega
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos hd]
  refine (add_le_add (mul_le_mul_of_nonneg_left hl hd.le) hn).trans ?_
  linarith

/-- Uniform multiplier and enlargement for all transformed sumsets.
No input set or radius has been selected. -/
theorem uniform (u : ι → (κ → ℚ) →ₗ[ℚ] (κ → ℚ)) :
    ∃ d C : ℤ, 0 < d ∧ 0 < C ∧
      ∀ i R, 0 < R → ∀ x y z : κ → ℚ, Box R x → Box R y → Box R z →
      Box (C * (d*R)) ((d:ℚ) • (x - y + u i z)) := by
  let g (p : ι × κ × κ) := (u p.1).toMatrix' p.2.1 p.2.2
  obtain ⟨d,hd,w,hw⟩ := clear g
  obtain ⟨M,hM,hm⟩ := row_bound fun i j k => w (i,j,k)
  refine ⟨d,M+2,hd,by omega,?_⟩
  intro i R hr x y z hx hy hz j
  obtain ⟨a,ea,ha⟩ := hx j
  obtain ⟨b,eb,hb⟩ := hy j
  choose v ev hv using hz
  let n := ∑ k, w (i,j,k) * v k
  refine ⟨d * (a - b) + n,?_,bound_three ha hb hd hM hr
    ((sum_bound (fun k => w (i,j,k)) hv).trans (mul_le_mul_of_nonneg_right (hm i j) hr.le))⟩
  rw [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply,ea,eb,mul_add,
    Int.cast_add,Int.cast_mul,Int.cast_sub]
  congr 1
  rw [← LinearMap.toMatrix'_mulVec]
  change (d : ℚ) * (∑ k, g (i,j,k) * z k) = (↑(∑ k, w (i,j,k) * v k) : ℚ)
  rw [mul_sum,Int.cast_sum]
  apply sum_congr rfl
  intro k _
  rw [← mul_assoc,hw,ev,Int.cast_mul]

/-- A second clearing of denominators places the prescribed vectors
inside an integral box of some positive radius. -/
theorem scale {A : Type} (f : A → κ → ℚ) (Z : Finset A) :
    ∃ (m : ℚ) (R : ℤ), m ≠ 0 ∧ 0 < R ∧ ∀ z ∈ Z, Box R (m • f z) := by
  obtain ⟨d,hd,w,hw⟩ := clear (fun p : Z × κ => f p.1.val p.2)
  have nn (p : Z × κ) (_ : p ∈ univ) : 0 ≤ |w p| := abs_nonneg _
  refine ⟨d,(∑ p, |w p|)+1,by exact_mod_cast hd.ne',by
    have := sum_nonneg nn
    omega,?_⟩
  intro z hz i
  let p : Z × κ := (⟨z,hz⟩,i)
  exact ⟨_,hw p,(single_le_sum nn (mem_univ p)).trans (by omega)⟩

end Paper8.Abelian
