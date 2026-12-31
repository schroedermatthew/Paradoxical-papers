import LampSpeed.Source

/-! Section 3. Read the inverse endpoint at the distinct Laurent exponents -i. -/

open LaurentPolynomial Finset
open LampSpeed.Strip
noncomputable section
namespace LampSpeed

variable {I G : Type} [Group G]

def path (g : I → G) (w : ℕ → I) : ℕ → G :=
  Nat.rec 1 fun i p => g (w i) * p
@[simp] lemma path_zero (g : I → G) (w : ℕ → I) : path g w 0 = 1 := rfl
lemma path_succ (g : I → G) (w : ℕ → I) (n : ℕ) :
    path g w (n+1) = g (w n) * path g w n := rfl

namespace Wreath
variable {M : Type} [AddCommGroup M] [Module R M] {k A : ℕ}

def step (z : M) : Wreath M := tau * put z

@[simp] lemma step_ht (z : M) : (step z).ht = 1 := rfl
@[simp] lemma step_inv_lamp (z : M) : ((step z)⁻¹).lamp = -z := by
  rw [step, mul_inv_rev]
  simp [put, tau, up]

lemma path_ht (z : I → M) (w : ℕ → I) (n : ℕ) :
    (path (step ∘ z) w n).ht = n := by
  induction n with
  | zero => simp
  | succ n ih => simp [path_succ, ih, add_comm]

lemma path_lamp (z : I → M) (w : ℕ → I) (n : ℕ) :
    ((path (step ∘ z) w n)⁻¹).lamp = - ∑ i ∈ range n, (T (-(i:ℤ)) : R) • z (w i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [path_succ, mul_inv_rev, mul_lamp, ih, inv_ht, path_ht, Function.comp_apply,
      step_inv_lamp, smul_neg, sum_range_succ, neg_add]

abbrev Digit (A : ℕ) := Fin (2*A+1)
abbrev Vec (k A : ℕ) := Fin k → Digit A

def value (i : Digit A) : ℤ := (i.val:ℤ) - A

lemma digit_bound (i : Digit A) : (value i).natAbs ≤ A := by
  unfold value
  have := i.isLt
  omega

def code (e : Fin k → M) (a : Vec k A) : M := ∑ j, value (a j) • e j

def write (e : Fin k → M) (Z : I → M) (s : I × Vec k A) : M := Z s.1 + code e s.2

private def poly (a : ℕ → Vec k A) (n : ℕ) (j : Fin k) : R :=
  ∑ i ∈ range n, value (a i j) • (T (-(i:ℤ)) : R)

private lemma read (a : ℕ → Vec k A) (n : ℕ) (j : Fin k) (i : ℕ) (hi : i < n) :
    (poly a n j).coeff (-(i : ℤ)) = value (a i j) := by
  unfold poly
  rw [AddMonoidAlgebra.coeff_sum, sum_apply, sum_eq_single_of_mem i (mem_range.mpr hi)]
  · rw [AddMonoidAlgebra.coeff_smul, smul_apply, T_apply]; simp
  · intro l _ hl
    rw [AddMonoidAlgebra.coeff_smul, smul_apply, T_apply]; simp [Ne.symm hl]

private lemma collect (e : Fin k → M) (a : ℕ → Vec k A) (n : ℕ) :
    ∑ i ∈ range n, (T (-(i:ℤ)) : R) • code e (a i) = ∑ j, poly a n j • e j := by
  unfold poly code
  simp only [smul_sum, sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [smul_assoc, smul_comm]

/-- For fixed background writes, no two different vectors of digits give
the same endpoint. The action itself can have stabilizers. -/
theorem recover {e : Fin k → M} (he : LinearIndependent R e) (Z : I → M)
    (w v : ℕ → I × Vec k A) (n : ℕ) (hz : ∀ i, (w i).1 = (v i).1)
    (h : path (step ∘ write e Z) w n = path (step ∘ write e Z) v n) :
    ∀ i < n, (w i).2 = (v i).2 := by
  have hx := congrArg (fun g : Wreath M => (g⁻¹).lamp) h
  change ((path (step ∘ write e Z) w n)⁻¹).lamp = ((path (step ∘ write e Z) v n)⁻¹).lamp at hx
  rw [path_lamp, path_lamp, neg_inj] at hx
  let a := fun i => (w i).2
  let b := fun i => (v i).2
  have hr : ∑ j, poly a n j • e j = ∑ j, poly b n j • e j := by
    rw [← collect, ← collect]
    simp only [write, hz, smul_add, sum_add_distrib, add_right_inj] at hx
    exact hx
  have hh := Fintype.linearIndependent_iff.mp he (fun j => poly a n j - poly b n j)
    (by simp only [sub_smul, sum_sub_distrib, hr, sub_self])
  intro i hi
  funext j
  have h₁ := congrArg (fun p : R => p.coeff (-(i:ℤ))) (sub_eq_zero.mp (hh j))
  change (poly a n j).coeff _ = (poly b n j).coeff _ at h₁
  rw [read a n j i hi, read b n j i hi] at h₁
  apply Fin.ext
  unfold value at h₁
  exact_mod_cast sub_left_inj.mp h₁

end Wreath
end LampSpeed
