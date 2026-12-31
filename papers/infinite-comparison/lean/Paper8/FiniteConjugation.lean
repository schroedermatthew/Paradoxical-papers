import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Finset.Basic

/-! §5.1. The finite set of allowed conjugates is fixed before the
length or the entries of the list of quotient lifts are known. -/

namespace Paper8

/-- The conjugation condition in Lemma 3. The multiplier is common to
all entries in a list. The subgroup and normality hypotheses are separate. -/
def FiniteConjugation {G Q : Type} [Group G] [Group Q] (π : G →* Q) (A : Subgroup G) : Prop :=
  ∀ S T : Finset G, (∀ s ∈ S, π s = 1) → (∀ t ∈ T, t ∈ A) →
  ∃ Z : Finset G, (∀ z ∈ Z, z ∈ A) ∧
    ∀ (p : ℕ) (h : Fin p → G), ∃ (r : Q) (u : Fin p → G), ∀ i,
      π (u i) = π (h i) * r ∧
      ∀ s ∈ S, ∀ t ∈ T, ((u i)⁻¹ * s * u i) * t * ((u i)⁻¹ * s * u i)⁻¹ ∈ Z

end Paper8
