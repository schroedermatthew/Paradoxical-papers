/- Changed on 1 January 2027, with a weaker hypothesis. The README of this folder lists the changes. -/
import Weiss.Extension
import Weiss.Fill

/-! # Fixed columns from finite alphabet choices

For a row of any length we start with empty columns at a sufficiently large
scale. Descending through powers of eight preserves the prescribed vacancy
bound. At the final scale the bound depends on the move set alone.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset FOne

namespace Weiss
namespace Fixed

private def columns (e : ℕ) : ℕ := 3 * (e + 1) + 1
private def radius (j : ℕ) : ℕ := 2 * 8 ^ j

/-- The extra power gives unbounded growth even when the supply exponent is zero. -/
private def vacancies (L d e j : ℕ) : ℕ := L * (d * radius j) ^ (e + 1)

private theorem radius_step (j : ℕ) : radius (j + 1) = radius j * 8 := by
  rw [radius, radius, pow_succ, Nat.mul_assoc]

private theorem vacancies_step (L d e j : ℕ) :
    vacancies L d e (j + 1) = vacancies L d e j * 8 ^ (e + 1) := by
  rw [vacancies, radius_step, ← Nat.mul_assoc d, Nat.mul_pow, ← Nat.mul_assoc, vacancies]

/-- With k equal to 2 raised to the number of columns, each of the two
loss terms uses exactly half the available vacancies at the next scale. -/
private theorem budget (L d e j : ℕ) :
    (vacancies L d e (j + 1) : ℝ) / 2 ^ columns e +
      (vacancies L d e (j + 1) : ℝ) / (↑(2 ^ columns e : ℕ) : ℝ) =
    (vacancies L d e j : ℝ) := by
  have hpow : (2 : ℝ) ^ columns e = 8 ^ (e + 1) * 2 := by
    rw [columns, pow_succ, pow_mul]
    norm_num
  rw [vacancies_step]
  push_cast
  rw [← add_div, hpow, div_eq_iff (by positivity)]
  ring

private theorem start_bound {L d : ℕ} (hL : 1 ≤ L) (hd : 1 ≤ d) (e Q : ℕ) :
    Q ≤ vacancies L d e Q := by
  calc
    Q ≤ 2 ^ Q := Nat.lt_two_pow_self.le
    _ ≤ 8 ^ Q := Nat.pow_le_pow_left (by decide) Q
    _ ≤ radius Q := Nat.le_mul_of_pos_left _ (by decide : 0 < 2)
    _ ≤ d * radius Q := Nat.le_mul_of_pos_left _ hd
    _ ≤ (d * radius Q) ^ (e + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
    _ ≤ vacancies L d e Q := Nat.le_mul_of_pos_left _ hL

variable {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]

private theorem empty_rows (S : Finset G) (Q C m : ℕ) (h : Q ≤ m) :
    PartialRows S X Q C m := by
  refine ⟨∅, fun _ _ _ => False, fun _ _ => id, fun _ _ => MeasurableSet.const False,
    fun _ _ => measurable_id, fun _ _ _ => False.elim, fun _ _ _ _ _ => False.elim, ?_⟩
  intro x
  simpa using h

/-- Descend from depth Q to the square of the original move set. The
coefficient L is common to all move sets and all row lengths. -/
private theorem partialRows [StandardBorelSpace X]
    {e : ℕ} (hsupply : ManySupply G X e)
    (hm : ∀ g : G, Measurable (fun x : X => g • x)) (ha : Centers G X) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ S : Finset G, SymmMoves S → ∀ Q : ℕ,
      PartialRows (S ^ 2) X Q (columns e) (vacancies L (Nat.log 2 S.card + 1) e 0) := by
  let k := 2 ^ columns e
  obtain ⟨L, hL, pick⟩ := hsupply k (Nat.pow_pos (by decide : 0 < 2))
  refine ⟨L, hL, ?_⟩
  intro S hs Q
  let d := Nat.log 2 S.card + 1
  have hd : 1 ≤ d := Nat.succ_pos _
  have hcard : S.card ≤ 2 ^ d := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) S.card).le
  have step (j : ℕ) : ManyPick (Adj (S ^ radius j) : X → X → Prop)
      Q (vacancies L d e (j + 1)) k := by
    have hr : 0 < radius j := by unfold radius; positivity
    have hbit : 0 < d * radius j := Nat.mul_pos hd hr
    apply pick _ (d * radius j) _ _ (hs.pow _) hbit
    · rw [pow_mul]
      exact card_pow_le.trans (Nat.pow_le_pow_left hcard _)
    · calc
        L * (d * radius j) ^ e ≤ vacancies L d e j :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hbit (Nat.le_succ e))
        _ ≤ vacancies L d e (j + 1) := by
          rw [vacancies_step]
          exact Nat.le_mul_of_pos_right _ (by positivity)
  have descend (j : ℕ) (rows : PartialRows (S ^ radius j) X Q (columns e) (vacancies L d e j)) :
      PartialRows (S ^ radius 0) X Q (columns e) (vacancies L d e 0) := by
    induction j with
    | zero => exact rows
    | succ j ih =>
      rw [radius_step, pow_mul] at rows
      exact ih (rows.extend hm ha (hs.pow _) (step j) (budget L d e j).le)
  exact descend Q (empty_rows _ _ _ _ (start_bound hL hd e Q))

end Fixed

variable {G X : Type*} [Group G] [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction G X] {e : ℕ}

/-- The number of columns is uniform in the move set, and one coefficient
controls the vacancy bound for every symmetric move set and every horizon. -/
theorem ManySupply.fixedRows (hsupply : ManySupply G X e)
    (hm : ∀ g : G, Measurable (fun x : X => g • x)) (ha : Centers G X) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ S : Finset G, SymmMoves S →
      FixedRows S X (3 * (e + 1) + 1) (L * ((Nat.log 2 S.card + 1) * 2) ^ (e + 1)) := by
  obtain ⟨L, hL, rows⟩ := Fixed.partialRows hsupply hm ha
  refine ⟨L, hL, fun S hs => ?_⟩
  exact fixedRows_of_partial hm hs (fun Q => ⟨rows S hs Q⟩)

/-- Fixed columns with a vacancy bound independent of the row length. -/
theorem fixedRows_of_manySupply (hsupply : ManySupply G X e)
    (hm : ∀ g : G, Measurable (fun x : X => g • x)) (ha : Centers G X) :
    ∃ C : ℕ, ∀ S : Finset G, SymmMoves S → ∃ H : ℕ, FixedRows S X C H := by
  obtain ⟨L, _, rows⟩ := hsupply.fixedRows hm ha
  exact ⟨3 * (e + 1) + 1, fun S hs => ⟨_, rows S hs⟩⟩

end Weiss
