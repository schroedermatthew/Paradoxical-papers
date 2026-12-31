import Paper7.Packing

/-!
# Paper 7, §2.2. Numbering the copies at both ends of an arrow

A local multiplicity table indexes its arrows by pairs (label, copy).
Choose once and for all an enumeration for each possible table. The source
and target tables can differ, but the pair (label, copy) is preserved.
-/

noncomputable section
open Classical

namespace Paper7.Flow

variable {m : ℕ}

/-- The first sum of multiplicities many indices enumerate exactly the arrows. -/
def enumerate (b : Fin m → ℕ) : Fin (∑ i, b i) ≃ (Σ i, Fin (b i)) :=
  (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])).symm

/-- Read an index. Beyond the arrows the positions represent stationary slots. -/
def dart (b : Fin m → ℕ) (t : ℕ) : Option (Fin m × ℕ) :=
  if h : t < ∑ i, b i then
    let u := enumerate b ⟨t,h⟩
    some (u.1, u.2.val)
  else none

/-- Rank a valid (label, copy) pair in the local enumeration. -/
def position (b : Fin m → ℕ) (i : Fin m) (k : ℕ) : ℕ :=
  if h : k < b i then ((enumerate b).symm ⟨i,⟨k,h⟩⟩).val else 0

theorem position_lt {b : Fin m → ℕ} {i : Fin m} {k : ℕ} (h : k < b i) :
    position b i k < ∑ j, b j := by
  rw [position, dite_eq_left h]
  exact Fin.isLt _

theorem dart_position {b : Fin m → ℕ} {i : Fin m} {k : ℕ} (h : k < b i) :
    dart b (position b i k) = some (i,k) := by
  have he : (⟨position b i k, position_lt h⟩ : Fin (∑ j, b j)) =
      (enumerate b).symm ⟨i,⟨k,h⟩⟩ := by
    ext
    exact dite_eq_left h
  rw [dart, dite_eq_left (position_lt h)]
  let read := fun u : (Σ j, Fin (b j)) => some (u.1,u.2.val)
  change read (enumerate b ⟨position b i k, position_lt h⟩) = _
  rw [he, Equiv.apply_symm_apply]

theorem dart_none {b : Fin m → ℕ} {t : ℕ} : dart b t = none ↔ (∑ i, b i) ≤ t := by
  unfold dart
  split <;> simp_all

theorem dart_some {b : Fin m → ℕ} {t : ℕ} (h : t < ∑ i, b i) :
    ∃ i k, dart b t = some (i,k) ∧ k < b i ∧ position b i k = t := by
  let u := enumerate b ⟨t,h⟩
  refine ⟨u.1, u.2.val, ?_, u.2.isLt, ?_⟩
  · rw [dart, dite_eq_left h]
  · rw [position, dite_eq_left u.2.isLt]
    simp [u]

end Paper7.Flow

