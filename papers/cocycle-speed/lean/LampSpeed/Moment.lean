import LampSpeed.Endpoints
import LampSpeed.StepMean

/-! Section 3. The mean height is additive. Symmetry removes the digit terms
from its expectation and their cost grows at most linearly in A. -/

open MeasureTheory Finset
open LampSpeed.Strip LampSpeed.Wreath
noncomputable section
namespace LampSpeed.Transport

variable {M N X I : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [MeasurableSpace X] [MulAction (Wreath M) X] {μ : Measure X}
    (t : Transport (Wreath M) N μ) (w : NormData N) (hm : t.Moment w) {k A : ℕ}

lemma mean_one : t.mean 1 = 0 := by simp [mean, height, t.identity]

def lampMean (hm : t.Moment w) : M →+ ℝ where
  toFun z := t.mean (put z)
  map_zero' := t.mean_one
  map_add' x y := by rw [put_add, t.mean_mul w hm]

def shiftMean (hm : t.Moment w) : ℤ →+ ℝ where
  toFun h := t.mean (up h)
  map_zero' := t.mean_one
  map_add' x y := by rw [up_add, t.mean_mul w hm]

include hm in
lemma mean_shift (h : ℤ) : t.mean (up h) = t.mean tau * h := by
  change t.shiftMean w hm h = _
  have he := map_zsmul (t.shiftMean w hm) h (1:ℤ)
  rw [zsmul_eq_mul, mul_one, zsmul_eq_mul, mul_comm] at he
  exact he

lemma expense_one : t.expense w 1 = 0 := by simp [expense, cost, t.identity, w.zero]

include hm
lemma expense_multiple (z : M) (n : ℤ) :
    t.expense w (put (n • z)) ≤ n.natAbs * t.expense w (put z) := by
  have h (m : ℕ) : t.expense w (put ((m:ℤ) • z)) ≤ m * t.expense w (put z) := by
    induction m with
    | zero => simp [t.expense_one w]
    | succ m ih =>
      rw [Nat.cast_succ, add_smul, one_smul, put_add]
      refine (t.expense_mul w hm _ _).trans ?_
      push_cast
      linarith
  cases n with
  | ofNat m => exact h m
  | negSucc m =>
    rw [show Int.negSucc m = -((m+1:ℕ):ℤ) by omega, neg_smul, put_neg, t.expense_inv w hm,
      Int.natAbs_neg, Int.natAbs_natCast]
    exact h _

lemma expense_sum (s : Finset I) (z : I → M) :
    t.expense w (put (∑ i ∈ s, z i)) ≤ ∑ i ∈ s, t.expense w (put (z i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [t.expense_one w]
  | @insert i s h ih =>
    rw [sum_insert h, sum_insert h, put_add]
    exact (t.expense_mul w hm _ _).trans (by gcongr)

variable [Fintype I] [Nonempty I]

def stepMap (e : Fin k → M) (Z : I → M) (A : ℕ) : I × Vec k A → Wreath M :=
  step ∘ write e Z

def drift (Z : I → M) : ℝ :=
  t.mean tau + (Fintype.card I : ℝ)⁻¹ * ∑ i, t.mean (put (Z i))

def Full {r : ℕ} (Z : I → M) (z : Fin r → M) : Prop :=
  (∃ i, Z i = 0) ∧ ∀ j, ∃ i, Z i = z j

omit [Nonempty I] in
theorem total_cost (e : Fin k → M) (Z : I → M) :
    ∃ B : ℕ, 0 < B ∧ ∀ A : ℕ, 0 < A → ∀ s, t.expense w (stepMap e Z A s) ≤ ((B*A : ℕ) : ℝ) := by
  let R₁ := t.expense w tau + ∑ i, t.expense w (put (Z i))
  let R₂ := ∑ j, t.expense w (put (e j))
  have h1 : 0 ≤ R₁ := add_nonneg (t.expense_nn w _) (sum_nonneg fun _ _ => t.expense_nn w _)
  have h2 : 0 ≤ R₂ := sum_nonneg fun _ _ => t.expense_nn w _
  obtain ⟨B,hB⟩ := exists_nat_gt (R₁ + R₂)
  refine ⟨B, by exact_mod_cast (show 0 < (B : ℝ) by linarith), ?_⟩
  rintro A hA ⟨i,a⟩
  have hz : t.expense w tau + t.expense w (put (Z i)) ≤ R₁ :=
    add_le_add le_rfl (single_le_sum (f := fun i => t.expense w (put (Z i)))
      (fun j _ => t.expense_nn w _) (mem_univ i))
  have hc : t.expense w (put (code e a)) ≤ (A:ℝ) * R₂ := by
    unfold Wreath.code R₂
    rw [mul_sum]
    refine (t.expense_sum w hm _ _).trans (sum_le_sum fun j _ => ?_)
    exact (t.expense_multiple w hm _ _).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast digit_bound (a j)) (t.expense_nn w _))
  change t.expense w (tau * put (Z i + code e a)) ≤ _
  rw [put_add, ← mul_assoc]
  refine (t.expense_mul w hm _ _).trans ((add_le_add
    ((t.expense_mul w hm _ _).trans hz) hc).trans ?_)
  have hA' : (1:ℝ) ≤ A := by exact_mod_cast hA
  push_cast
  nlinarith

omit [Fintype I] [Nonempty I] in
private theorem cancel_codes (e : Fin k → M) (A : ℕ) :
    (∑ a : Vec k A, t.mean (put (code e a))) = 0 := by
  let r : Equiv.Perm (Vec k A) := Equiv.piCongrRight fun _ => Fin.revPerm
  have hc (a : Vec k A) : code e (r a) = -code e a := by
    unfold Wreath.code
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    have hd : value (r a j) = -value (a j) := by
      change value (a j).rev = _
      unfold value
      rw [Fin.val_rev]
      have ha := (a j).isLt
      omega
    rw [hd, neg_smul]
  let ℓ := t.lampMean w hm
  have h := Equiv.sum_comp r (fun a => ℓ (code e a))
  simp only [hc, map_neg, sum_neg_distrib] at h
  change ∑ a : Vec k A, ℓ (code e a) = 0
  linarith

theorem average_height (e : Fin k → M) (Z : I → M) (A : ℕ) :
    (Fintype.card (I × Vec k A) : ℝ)⁻¹ * ∑ s, t.mean (stepMap e Z A s) = t.drift Z := by
  rw [Fintype.sum_prod_type]
  have h (i : I) (a : Vec k A) : t.mean (stepMap e Z A (i,a)) =
      t.mean tau + t.mean (put (Z i)) + t.mean (put (code e a)) := by
    change t.mean (tau * put (Z i + code e a)) = _
    rw [put_add, ← mul_assoc, t.mean_mul w hm, t.mean_mul w hm]
  simp only [h, sum_add_distrib, cancel_codes t w hm, sum_const, card_univ, nsmul_eq_mul,
    add_zero, ← mul_sum, Fintype.card_prod, Nat.cast_mul, drift]
  have hI : (Fintype.card I : ℝ) ≠ 0 := by positivity
  have hV : (Fintype.card (Vec k A) : ℝ) ≠ 0 := by positivity
  field_simp

end LampSpeed.Transport
