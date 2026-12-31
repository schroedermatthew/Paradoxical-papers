import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Int.LeastGreatest

/-!
# Paper 7, §§3.3–3.4 and 7.1–7.4

An odd palette admits two large median pools, even at different heights.
The selection lemma allows the reservation of a prescribed unsigned pair.
-/

noncomputable section

namespace Paper7.Threshold

/-- The palette has 2d − 1 colors, where d = 2n + 1. -/
abbrev Palette (n : ℕ) := Fin (4 * n + 1)

variable {n : ℕ}

/-- A median has at least 2n + 1 colors on each weak side. -/
def IsMedian (f : Palette n → ℤ) (m : ℤ) : Prop :=
  2*n + 1 ≤ (Finset.univ.filter fun i => m ≤ f i).card ∧
  2*n + 1 ≤ (Finset.univ.filter fun i => f i ≤ m).card

/-- §§3.3 and 7.1. Take the largest threshold with at least 2n + 1 values above or at it. -/
theorem exists_median (f : Palette n → ℤ) : ∃ m, IsMedian f m := by
  have hne : (Finset.univ : Finset (Palette n)).Nonempty := ⟨0, Finset.mem_univ _⟩
  let P := fun z => 2*n + 1 ≤ (Finset.univ.filter fun i => z ≤ f i).card
  have hb : ∃ z, ∀ k, P k → k ≤ z := by
    refine ⟨Finset.univ.sup' hne f, fun k hk => ?_⟩
    unfold P at hk
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega) hk)
    exact (Finset.mem_filter.mp hi).2.trans (Finset.le_sup' f (Finset.mem_univ i))
  have hi : ∃ z, P z := by
    refine ⟨Finset.univ.inf' hne f, ?_⟩
    have eq : (Finset.univ.filter fun i => Finset.univ.inf' hne f ≤ f i) = Finset.univ :=
      Finset.filter_true_of_mem fun i h => Finset.inf'_le f h
    unfold P
    rw [eq, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨m, hm, hmax⟩ := Int.exists_greatest_of_bdd hb hi
  refine ⟨m, hm, ?_⟩
  have hlt : ¬ P (m+1) := fun h => (by have := hmax _ h; omega)
  unfold P at hlt
  have add := (Finset.univ : Finset (Palette n)).card_filter_add_card_filter_not
    (fun i => m+1 ≤ f i)
  simp only [not_le, Int.lt_add_one_iff, Finset.card_univ, Fintype.card_fin] at add
  omega

def median (f : Palette n → ℤ) : ℤ := (exists_median f).choose

theorem isMedian_median (f : Palette n → ℤ) : IsMedian f (median f) :=
  (exists_median f).choose_spec

@[simp] theorem median_const (n : ℕ) (z : ℤ) : median (fun _ : Palette n => z) = z := by
  have h := isMedian_median (fun _ : Palette n => z)
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega) h.1)
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega) h.2)
  exact le_antisymm (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

/-- §§3.4, 7.3 and 7.4. Choose incoming colors first and outgoing colors second,
outside a set of reserved colors. The two lists may be evaluated at different times. -/
theorem select_pools (f g : Palette n → ℤ) (reserved : Finset (Palette n)) {a b : ℕ}
    (room : a + b + reserved.card ≤ 2*n + 1) :
    ∃ I O : Finset (Palette n), I.card = a ∧ O.card = b ∧ Disjoint I O ∧
      Disjoint reserved I ∧ Disjoint reserved O ∧
      (∀ i ∈ I, median f ≤ f i) ∧ (∀ j ∈ O, g j ≤ median g) := by
  let U := Finset.univ.filter fun i => median f ≤ f i
  let V := Finset.univ.filter fun i => g i ≤ median g
  have hU : 2*n + 1 ≤ U.card := (isMedian_median f).1
  have hV : 2*n + 1 ≤ V.card := (isMedian_median g).2
  obtain ⟨I, hi, hcard⟩ := Finset.exists_subset_card_eq
    (show a ≤ (U \ reserved).card by have := Finset.le_card_sdiff reserved U; omega)
  obtain ⟨O, ho, hcard'⟩ := Finset.exists_subset_card_eq
    (show b ≤ ((V \ reserved) \ I).card by
      have h₁ := Finset.le_card_sdiff reserved V
      have h₂ := Finset.le_card_sdiff I (V \ reserved)
      omega)
  have ho' : O ⊆ V \ reserved := ho.trans Finset.sdiff_subset
  exact ⟨I, O, hcard, hcard', Finset.disjoint_sdiff.mono_right ho,
    Finset.disjoint_sdiff.mono_right hi, Finset.disjoint_sdiff.mono_right ho',
    fun _ h => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hi h)).1).2,
    fun _ h => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (ho' h)).1).2⟩

/-- Compare the sums with the corresponding multiples of the medians, allowing
departure costs below the values of the second list. -/
theorem median_totals (f g w : Palette n → ℤ) (hw : ∀ c, w c ≤ g c)
    (reserved : Finset (Palette n)) {a b : ℕ} (room : a + b + reserved.card ≤ 2*n + 1) :
    ∃ I O : Finset (Palette n), I.card = a ∧ O.card = b ∧ Disjoint I O ∧
      Disjoint reserved I ∧ Disjoint reserved O ∧
      (a : ℤ) * median f ≤ ∑ i ∈ I, f i ∧ (∑ j ∈ O, w j) ≤ (b : ℤ) * median g := by
  obtain ⟨I, O, hi, ho, hio, hri, hro, hu, hv⟩ := select_pools f g reserved room
  refine ⟨I, O, hi, ho, hio, hri, hro, ?_, ?_⟩
  · simpa [hi] using Finset.sum_le_sum hu
  · have h : ∀ j ∈ O, w j ≤ median g := fun j hj => (hw j).trans (hv j hj)
    simpa [ho] using Finset.sum_le_sum h

/-- Strong induction over integer heights starting at any finite lower cutoff. -/
theorem by_height {P : ℤ → Prop} (low : ℤ) (base : ∀ t < low, P t)
    (step : ∀ t, low ≤ t → (∀ q < t, P q) → P t) (t : ℤ) : P t := by
  suffices ∀ j : ℕ, ∀ u : ℤ, u < low + j → P u from this (t - low + 1).toNat t (by omega)
  intro j
  induction j with
  | zero => simpa using base
  | succ j ih =>
    intro u hu
    rcases lt_or_ge u low with h | h
    · exact base u h
    · exact step u h fun q hq => ih q (by omega)

end Paper7.Threshold
