import LampDimension.Diameter

/-! # §5.2. Lemma 3 for general probability measures on word balls -/

open Finset
open scoped Classical
noncomputable section
namespace LampDimension
open Bernoulli

/-- A probability for each x. A finite support S x suffices since every
ball has a finite word window. Zero entries are allowed. -/
structure Kernel (D : ℕ) where
  S : W → Finset W
  w : W → W → ℝ
  nonneg : ∀ x z, 0 ≤ w x z
  zero : ∀ x z, z ∉ S x → w x z = 0
  total : ∀ x, ∑ z ∈ S x, w x z = 1
  inside : ∀ x, ∀ z ∈ S x, short D (x*z⁻¹)

namespace Kernel
variable {s D : ℕ} {ε : ℝ} (p : Kernel D)

def avg (x : W) (f : W → ℝ) := ∑ z ∈ p.S x, p.w x z * f z

theorem expand (x : W) (f : W → ℝ) (A : Finset W) (sub : p.S x ⊆ A) :
    p.avg x f = ∑ z ∈ A, p.w x z * f z :=
  sum_subset sub fun z _ n => by rw [p.zero x z n,zero_mul]

theorem const (x : W) (c : ℝ) : p.avg x (fun _ => c) = c := by
  rw [avg,← sum_mul,p.total,one_mul]

def tv (x y : W) := (∑ z ∈ p.S x ∪ p.S y, |p.w x z - p.w y z|) / 2

/-- The total mass cancels after centering the test at the midpoint. -/
theorem test (x y : W) (f : W → ℝ) {a : ℝ} (b : ∀ z, 0 ≤ f z ∧ f z ≤ a) :
    p.avg x f - p.avg y f ≤ p.tv x y * a := by
  let T := p.S x ∪ p.S y
  have sub : p.S x ⊆ T := subset_union_left
  have sub' : p.S y ⊆ T := subset_union_right
  have mass : ∑ z ∈ T, (p.w x z - p.w y z) = 0 := by
    rw [sum_sub_distrib,← sum_subset sub (fun z _ hz => p.zero x z hz),
      ← sum_subset sub' (fun z _ hz => p.zero y z hz),p.total,p.total,sub_self]
  have h : ∑ z ∈ T, (p.w x z * f z - p.w y z * f z) * 2 ≤
      ∑ z ∈ T, (|p.w x z - p.w y z| * a + (p.w x z - p.w y z)*a) := by
    apply sum_le_sum
    intro z _
    rcases le_total (p.w x z) (p.w y z) with e|e
    · rw [abs_of_nonpos (sub_nonpos.mpr e)]
      linarith [mul_le_mul_of_nonneg_right e (b z).1]
    · rw [abs_of_nonneg (sub_nonneg.mpr e)]
      linarith [mul_le_mul_of_nonneg_left (b z).2 (sub_nonneg.mpr e)]
  rw [sum_add_distrib,← sum_mul,← sum_mul,← sum_mul,mass,sum_sub_distrib,
    ← p.expand _ _ _ sub,← p.expand _ _ _ sub'] at h
  unfold tv
  unfold T at h
  linarith

def close (s : ℕ) (ε : ℝ) := ∀ x g, short s g → p.tv x (g*x) ≤ ε

variable {p} (h : p.close s ε)
include h

theorem along (l : ℕ) (x g : W) (hg : short (s*l) g)
    (f : W → ℝ) {a : ℝ} (pos : 0 ≤ a) (b : ∀ z, 0 ≤ f z ∧ f z ≤ a) :
    p.avg x f - p.avg (g*x) f ≤ l*ε*a := by
  induction l generalizing x g with
  | zero =>
    obtain ⟨w,hw,_,rfl⟩ := hg
    have a : w = [] := List.length_eq_zero_iff.mp (by simpa using hw)
    simp [a]
  | succ l ih =>
    rw [Nat.mul_succ] at hg
    obtain ⟨u,v,hu,hv,rfl⟩ := split_word hg
    have e := (p.test x (v*x) f b).trans (mul_le_mul_of_nonneg_right (h x v hv) pos)
    rw [Nat.cast_succ,mul_assoc u v x]
    linarith [ih (v*x) u hu]

def spend (p : Kernel D) (j : ℕ) (x : W) :=
  p.avg x (fun z => cost j (x*z⁻¹))

theorem marginals : Protected.Marginals s D ε 1 p.spend := by
  refine ⟨zero_lt_one,fun j x => ?_,fun k x => ?_,?_⟩
  · exact sum_nonneg fun z _ => mul_nonneg (p.nonneg x z) (by unfold cost; positivity)
  · unfold spend avg
    rw [sum_comm,one_mul]
    conv_rhs => rw [← p.const x (D:ℝ)]
    refine sum_le_sum fun z hz => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (cost_sum (p.inside x z hz) k) (p.nonneg x z)
  intro l k high le x j hj
  let g := edit j k
  have shortg : short (s*l) g := by
    obtain ⟨w,b,ok,a⟩ := edit_cost j k
    exact ⟨w,by omega,ok,a⟩
  let f := fun z => min (k:ℝ) (cost j (g*x*z⁻¹))
  have b (z) : 0 ≤ f z ∧ f z ≤ k :=
    ⟨le_min (Nat.cast_nonneg _) (by unfold cost; positivity),min_le_left _ _⟩
  have variation := along h l x g shortg f (Nat.cast_nonneg _) b
  have upper : p.avg (g*x) f ≤ p.spend j (g*x) :=
    sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (p.nonneg _ _)
  have lower : (k:ℝ) ≤ p.spend j x + p.avg x f := by
    conv_lhs => rw [← p.const x (k:ℝ)]
    unfold spend avg
    rw [← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (p.nonneg _ _)
    unfold f
    rw [mul_assoc g,← sub_le_iff_le_add']
    exact le_min (sub_le_self _ (by unfold cost; positivity))
      (sub_le_iff_le_add'.mpr (edit_lower j k (x*z⁻¹)))
  linarith [mul_le_mul_of_nonneg_right high (Nat.cast_nonneg (α := ℝ) k)]

omit h in
/-- The paper's Lemma 3, including nonintegral radii. -/
theorem lemma3 {R : ℝ} (d : 0 ≤ R) (p : Kernel ⌊R⌋₊) (h : p.close s ε)
    (pos : 0 < ε) (half : ε ≤ 1/2) : (1/576:ℝ)*((s:ℝ)/ε)^2 ≤ R :=
  ((marginals h).quadratic pos half).trans (Nat.floor_le d)

end Kernel
end LampDimension
