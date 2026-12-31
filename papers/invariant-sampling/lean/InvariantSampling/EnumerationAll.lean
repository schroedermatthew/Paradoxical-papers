import OccasionalBounds.EnumerationAll
import InvariantSampling.Sides

/-! §1. Convert the class listing from Occasional Bounds to the convention used here. -/
open Set
namespace InvariantSampling
variable {X : Type} [MeasurableSpace X] {E : Setoid X}

def CountableBorel (E : Setoid X) : Prop :=
  Measurable (fun z : X × X => E.r z.1 z.2) ∧ ∀ x, {y | E.r x y}.Countable

theorem CountableBorel.listed [StandardBorelSpace X] (h : CountableBorel E) :
    Nonempty (Enumeration E) := by
  obtain ⟨a⟩ := OccasionalBounds.CountableBorel.listed (E := E) h
  refine ⟨⟨fun i x => a.atIndex x i,a.borel,fun x y => ?_⟩⟩
  change y ∈ {z | E.r x z} ↔ y ∈ range (a.atIndex x)
  rw [a.range_eq]

end InvariantSampling
