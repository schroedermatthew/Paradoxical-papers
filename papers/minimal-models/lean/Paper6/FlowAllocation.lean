import Paper5.Basic

/-! # §7.1. Ordered allocation of the outgoing sum

The first available label carries a bit. Fill the remaining labels from left
to right, starting at −C. The amount left after each label is a positive part.
-/

noncomputable section
namespace Paper6.Flow
open Finset

variable {n : ℕ}

/-- Amount allocated to one label from a budget of unit increments. -/
def increment (C T : ℤ) (s : Finset (Fin n)) (i : Fin n) : ℤ :=
  let u := T - (s.filter (· < i)).card * (2*C)
  max 0 u - max 0 (u - 2*C)

/-- The increments telescope in increasing order of the labels. -/
theorem increment_sum (C T : ℤ) (s : Finset (Fin n)) :
    ∑ i ∈ s, increment C T s i = max 0 T - max 0 (T - s.card * (2*C)) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert i s hs ih =>
    have hi : i ∉ s := fun h => (lt_irrefl _ (hs i h))
    have old : ∑ j ∈ s, increment C T (insert i s) j = ∑ j ∈ s, increment C T s j := by
      refine sum_congr rfl fun j hj => ?_
      simp [increment, filter_insert, (hs j hj).not_gt]
    have last : (insert i s).filter (· < i) = s := by
      simpa [filter_insert] using (filter_eq_self.mpr hs : s.filter (· < i) = s)
    rw [sum_insert hi, old, ih, card_insert_of_notMem hi]
    simp only [increment, last, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [← sub_sub]
    omega

/-- Start at −C on every unreserved slot and use t + |s|C increments. -/
def fill (C : ℤ) (s : Finset (Fin n)) (t : ℤ) (i : Fin n) : ℤ :=
  -C + increment C (t + s.card*C) s i

theorem fill_bound {C : ℤ} (hC : 0 ≤ C) (s : Finset (Fin n)) (t : ℤ) (i : Fin n) :
    |fill C s t i| ≤ C := by
  simp only [fill, increment, abs_le]
  omega

theorem fill_mono (C : ℤ) (hC : 0 ≤ C) (s : Finset (Fin n)) {a b : ℤ} (hab : a ≤ b) (i : Fin n) :
    fill C s a i ≤ fill C s b i := by
  simp only [fill, increment]
  omega

theorem fill_sum (C : ℤ) (s : Finset (Fin n)) (t : ℤ) (ht : |t| ≤ s.card*C) :
    ∑ i ∈ s, fill C s t i = t := by
  simp only [fill, sum_add_distrib, sum_const, nsmul_eq_mul, increment_sum, mul_neg]
  rw [show (s.card : ℤ) * (2*C) = 2 * (s.card*C) by ring]
  rw [abs_le] at ht
  omega

/-- Remove just the first label, leaving the empty set unchanged. -/
def rest (s : Finset (Fin n)) : Finset (Fin n) :=
  if h : s.Nonempty then s.erase (s.min' h) else ∅

/-- Keep the reserved bit fixed throughout the iteration and put zero on
all slots that are not variable. -/
def readSlot (s : Finset (Fin n)) (a : ℤ) (i : Fin n) (u : ℤ) : ℤ :=
  if i ∈ rest s then u else if i ∈ s then a else 0

theorem reserved (s : Finset (Fin n)) (a u : ℤ) (h : s.Nonempty) :
    readSlot s a (s.min' h) u = a := by
  simp [readSlot, rest, h, min'_mem]

theorem readSlot_sum (s : Finset (Fin n)) (a : ℤ) (f : Fin n → ℤ) (h : s.Nonempty) :
    ∑ i ∈ s, readSlot s a i (f i) = a + ∑ i ∈ rest s, f i := by
  rw [← add_sum_erase s _ (min'_mem s h), reserved]
  simp only [rest, dite_eq_left h]
  congr 1
  exact sum_congr rfl fun i hi => by simp [readSlot, rest, h, hi]

/-- The allocation example in §7.1. -/
theorem fill_example :
    (fun i : Fin 4 => fill 2 univ 1 i) = ![2,2,-1,-2] := by
  funext i
  fin_cases i <;> decide

end Paper6.Flow
