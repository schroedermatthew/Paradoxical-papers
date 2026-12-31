import Paper7.BinaryWords
import Paper7.Exchange

/-! # Paper 7, Proposition 6. A single tree for every depth

The exchanged compression preserves the exact range. Each mark comes
with the two positive inputs, the actual excursion and the opposed return.
The finite set at depth r counts distinct rooted types.
-/

noncomputable section
open Function Set Paper7.Threshold
open Paper7.Arrays.Example (Γ)
namespace Paper7.TreeGame

theorem proposition6 {f : X 2 → X 2} (h : Within 2 3 f) (s : Fine.Choice 2 3 f) :
    ∃ (g : X 2 → X 2) (hg : Within 2 3 g) (u : Fine.Choice 2 3 g),
      range g = range f ∧ u.Normal ∧ (∃ A : Exchange.Schedule, u.w = A.limit s.w) ∧
      ∃ x : X 2, ∀ r : ℕ, ∃ (a : Γ 2) (A : Finset (X 2)),
        (2 * 2^r + 4) / 5 ≤ A.card ∧
        ∀ y ∈ A, BinaryBelow r (a • x) y ∧ u.ExcursionMark hg.2.1 y := by
  obtain ⟨g,hg,e,u,normal,lim⟩ := exchange_schedule h s
  exact ⟨g,hg,u,e,normal,lim,u.proposition6 hg normal⟩

theorem proposition6_of_radius {f : X 2 → X 2} (h : Within 2 3 f) :
    ∃ (g : X 2 → X 2) (hg : Within 2 3 g) (u : Fine.Choice 2 3 g),
      range g = range f ∧ u.Normal ∧
      ∃ x : X 2, ∀ r : ℕ, ∃ (a : Γ 2) (A : Finset (X 2)),
        (2 * 2^r + 4) / 5 ≤ A.card ∧
        ∀ y ∈ A, BinaryBelow r (a • x) y ∧ u.ExcursionMark hg.2.1 y := by
  obtain ⟨s⟩ := Fine.choose_words (fun g => (continuous_const_smul g).measurable)
    f h.1 h.2.2.2
  obtain ⟨g,hg,u,e,hu,_,marks⟩ := proposition6 h s
  exact ⟨g,hg,u,e,hu,marks⟩

end Paper7.TreeGame
