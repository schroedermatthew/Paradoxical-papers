import RandomFinitePartitions.Strengthen
import OccasionalBounds.EnumerationAll

/-! §4. Use the enumeration theorem on a countable Borel relation.
The one-function criterion works for any admissible choice of balls. -/
open OccasionalBounds
namespace RandomFinitePartitions.Results
variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {E : Setoid X}

theorem countable_borel (h : CountableBorel E) :
    (Amenable E ↔ FreeStages E) ∧ (JoinedStages E ↔ Amenable E ∧ AllBounds E) ∧
    (∃ B : Geometry E, (Amenable E ∧ AllBounds E) ↔ OneBound B) ∧
    (∀ B : Geometry E, ((Amenable E ∧ AllBounds E) ↔ OneBound B)) := by
  obtain ⟨D⟩ := h.listed
  exact ⟨proposition4 D.geometry, (theoremC D.geometry).1,
    ⟨D.geometry,(theoremC D.geometry).2⟩,fun B => (theoremC B).2⟩

#print axioms countable_borel
end RandomFinitePartitions.Results
