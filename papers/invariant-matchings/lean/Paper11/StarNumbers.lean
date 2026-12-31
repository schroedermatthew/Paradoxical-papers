import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Paper 11: what one star detects (Section 9.1)

Here `d = q n`, and `n` is the number `p = d / q` of the text. The arms are numbered from `0`. The first `n` arms have the coefficient `d - n`, the others `-n`. The groups are the
residue classes modulo `n`: each group has `q` arms and exactly one of the first `n` arms. The selected group is the class of the arm `0`.
-/

namespace Paper11

variable {d n q : ℕ}

/-- The coefficient of an arm. -/
def coef (n : ℕ) (j : Fin d) : ℤ := if j.1 < n then (d : ℤ) - n else -(n : ℤ)

/-- The group of an arm. -/
def grp (n : ℕ) (j : Fin d) : ℕ := j.1 % n

/-- The sum over all arms as a double sum. -/
theorem sum_arms {A : Type*} [AddCommMonoid A] (hd : d = q * n) (f : ℕ → A) : ∑ j : Fin d, f j.1 = ∑ x : Fin q, ∑ y : Fin n, f (y.1 + n * x.1) := by
  subst hd
  rw [← Fintype.sum_prod_type (f := fun v : Fin q × Fin n => f (v.2.1 + n * v.1.1))]
  exact (Equiv.sum_comp finProdFinEquiv fun j : Fin (q * n) => f j.1).symm

theorem lt_iff_first {x : Fin q} {y : Fin n} : y.1 + n * x.1 < n ↔ x.1 = 0 := by
  constructor
  · intro h
    by_contra hx
    have h1 : n * 1 ≤ n * x.1 := Nat.mul_le_mul_left n (Nat.one_le_iff_ne_zero.2 hx)
    omega
  · intro h; rw [h, mul_zero, add_zero]; exact y.2

/-- The sum of the loads on the first `n` arms. -/
theorem sum_coef_mul (l : Fin d → ℤ) : ∑ j, coef n j * l j = d * (∑ j : Fin d, if j.1 < n then l j else 0) - n * ∑ j, l j := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coef]; split_ifs <;> ring

/-- **Formula (4).** If the loads sum to `k`, then the weighted sum is `d` times the sum over the first `n` arms minus `n k`. -/
theorem formula4 {l : Fin d → ℤ} {k : ℤ} (hl : ∑ j, l j = k) : ∑ j, coef n j * l j = d * (∑ j : Fin d, if j.1 < n then l j else 0) - n * k := by
  rw [sum_coef_mul, hl]

/-- Vanishing of the weighted sum forces the first `n` loads to sum to `k / q`. -/
theorem first_sum_of_vanishing (hd : d = q * n) (hn : 0 < n) {l : Fin d → ℤ} {k : ℤ} (hl : ∑ j, l j = k) (h0 : ∑ j, coef n j * l j = 0) :
    (q : ℤ) * (∑ j : Fin d, if j.1 < n then l j else 0) = k := by
  rw [formula4 hl] at h0
  have h1 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : (d : ℤ) = q * n := by exact_mod_cast hd
  rw [h2] at h0
  exact mul_left_cancel₀ h1 (by linear_combination h0)

/-- Each group has `q` arms. -/
theorem sum_group {A : Type*} [AddCommMonoid A] (hd : d = q * n) {a : ℕ} (ha : a < n) (f : ℕ → A) :
    (∑ j : Fin d, if grp n j = a then f j.1 else 0) = ∑ x : Fin q, f (a + n * x.1) := by
  refine (sum_arms hd fun i : ℕ => if i % n = a then f i else 0).trans (Finset.sum_congr rfl fun x _ => ?_)
  rw [Finset.sum_eq_single (⟨a, ha⟩ : Fin n)]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, ite_eq_left rfl]
  · intro y _ hy
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.2]
    exact ite_eq_right fun h => hy (Fin.ext h)
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem card_group (hd : d = q * n) {a : ℕ} (ha : a < n) : (∑ j : Fin d, if grp n j = a then 1 else 0) = q := by
  rw [sum_group hd ha fun _ => 1]; simp

/-- **The coefficients of each group sum to zero.** -/
theorem sum_coef_group (hd : d = q * n) (hq : 0 < q) {a : ℕ} (ha : a < n) : (∑ j : Fin d, if grp n j = a then coef n j else 0) = 0 := by
  have h1 := sum_group (A := ℤ) hd ha fun i => if i < n then (d : ℤ) - n else -(n : ℤ)
  refine h1.trans ?_
  have h2 : ∀ x : Fin q, (if a + n * x.1 < n then (d : ℤ) - n else -(n : ℤ)) = (if x = ⟨0, hq⟩ then (d : ℤ) else 0) - n := fun x => by
    have h3 : a + n * x.1 < n ↔ x = ⟨0, hq⟩ := (lt_iff_first (y := ⟨a, ha⟩)).trans ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    by_cases h : x = ⟨0, hq⟩
    · rw [ite_eq_left (h3.2 h), ite_eq_left h]
    · rw [ite_eq_right fun h' => h (h3.1 h'), ite_eq_right h, zero_sub]
  rw [Finset.sum_congr rfl fun x _ => h2 x, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hd]
  push_cast; ring

/-- **All coefficients sum to zero.** -/
theorem sum_coef (hd : d = q * n) (hq : 0 < q) : ∑ j : Fin d, coef n j = 0 := by
  have h1 := sum_coef_mul (n := n) (d := d) fun _ => (1 : ℤ)
  simp only [mul_one] at h1
  rw [h1]
  have h2 : (∑ j : Fin d, if j.1 < n then (1 : ℤ) else 0) = n := by
    have h3 := sum_arms hd fun i => if i < n then (1 : ℤ) else 0
    rw [h3, Finset.sum_eq_single (⟨0, hq⟩ : Fin q)]
    · rw [Finset.sum_congr rfl fun y _ => ite_eq_left (lt_iff_first.2 rfl)]; simp
    · intro x _ hx
      exact Finset.sum_eq_zero fun y _ => ite_eq_right fun h => hx (Fin.ext (lt_iff_first.1 h))
    · exact fun h => (h (Finset.mem_univ _)).elim
  rw [h2]; simp [mul_comm]

/-- The arm of a group among the first `n` arms. -/
def lead (hd : d = q * n) (hq : 0 < q) (hn : 0 < n) (j : Fin d) : Fin d := ⟨grp n j, lt_of_lt_of_le (Nat.mod_lt _ hn) (by rw [hd]; exact Nat.le_mul_of_pos_left n hq)⟩

theorem lead_lt (hd : d = q * n) (hq : 0 < q) (hn : 0 < n) (j : Fin d) : (lead hd hq hn j).1 < n := Nat.mod_lt _ hn
theorem grp_lead (hd : d = q * n) (hq : 0 < q) (hn : 0 < n) (j : Fin d) : grp n (lead hd hq hn j) = grp n j := Nat.mod_eq_of_lt (Nat.mod_lt _ hn)
theorem lead_of_lt (hd : d = q * n) (hq : 0 < q) (hn : 0 < n) {j : Fin d} (hj : j.1 < n) : lead hd hq hn j = j := Fin.ext (Nat.mod_eq_of_lt hj)

/-- **The positive witness.** The load `k / q` on each selected arm and zero on the others has sum `k`, and the weighted sum vanishes. -/
theorem witness (hd : d = q * n) (hq : 0 < q) (hn : 0 < n) (c : ℤ) :
    (∑ j : Fin d, if grp n j = 0 then c else 0) = q * c ∧ (∑ j : Fin d, coef n j * if grp n j = 0 then c else 0) = 0 := by
  constructor
  · rw [sum_group hd hn fun _ => c]; simp
  · have h1 := sum_coef_group hd hq hn
    have h2 : ∀ j : Fin d, (coef n j * if grp n j = 0 then c else 0) = (if grp n j = 0 then coef n j else 0) * c := fun j => by split_ifs <;> ring
    rw [Finset.sum_congr rfl fun j _ => h2 j, ← Finset.sum_mul, h1, zero_mul]

end Paper11
