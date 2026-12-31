import Paper5.AmenableSelect
import Paper5.Corollaries

/-!
# Amenability gives comparison for constant stacks

This is the instance of comparison used in Theorem A(d). We prove it
directly for actions, with finite slices, clopen augmentation and
approximately equivariant weights. No freeness hypothesis is needed.
-/

namespace Paper5
open TopologicalSpace
variable {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  [ContinuousConstSMul Γ X] [CompactSpace X] [ZeroDimensionalSpace X]

theorem TopologicallyAmenable.comparison (h : TopologicallyAmenable Γ X) : Comparison Γ X := by
  intro a b fits
  obtain ⟨p⟩ := Amenable.triple_of_fits fits
  obtain ⟨q⟩ := Amenable.Triple.select p h
  simpa only [Fintype.card_fin] using Amenable.fits_of_packing q

theorem theoremA_d [T2Space X] (h : TopologicallyAmenable Γ X)
    (no : ¬ HasInvariantProbability Γ X) : TwoCopies Γ X :=
  twoCopies_of_comparison h.comparison no

theorem TopologicallyAmenable.equidecomp_iff (h : TopologicallyAmenable Γ X)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    Equidecomp Γ X i j ↔ (period Γ X : ℤ) ∣ (j : ℤ) - i :=
  comparison_iff h.comparison hi hj

/-- In particular, the examples with threshold at least two in
Proposition 2 cannot be topologically amenable. -/
theorem TopologicallyAmenable.threshold_one (h : TopologicallyAmenable Γ X)
    (hk : 0 < period Γ X) : IsLeast {s | Changes Γ X s} 1 := by
  refine ⟨⟨le_rfl,_,hk,?_⟩,fun _ hs => hs.1⟩
  rw [h.equidecomp_iff le_rfl (by omega)]
  simp

theorem TopologicallyAmenable.first_doubling (h : TopologicallyAmenable Γ X)
    (hk : 0 < period Γ X) :
    IsLeast {n : ℕ | 1 ≤ n ∧ Equidecomp Γ X n (n+n)} (period Γ X) := by
  refine ⟨⟨hk,?_⟩,?_⟩
  · rw [h.equidecomp_iff hk (by omega)]
    simp
  · rintro n ⟨hn,he⟩
    have dd := he.dvd
    rw [Nat.cast_add,add_sub_cancel_left,Int.natCast_dvd_natCast] at dd
    exact Nat.le_of_dvd hn dd

end Paper5
