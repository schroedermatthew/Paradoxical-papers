import LampDimension.Rates
import LampDimension.Copies
import Mathlib.Probability.UniformOn

/-! # §§4.1–4.2. Independent uniform priority arrays on a finite support -/

noncomputable section
open scoped Classical
open MeasureTheory
namespace LampDimension

abbrev Prio (M H Q : ℕ) := Fin M → Fin H → Fin Q

abbrev prioLaw (M H Q : ℕ) := ProbabilityTheory.uniformOn (Set.univ : Set (Prio M H Q))

namespace Prio
variable {X : Type} {H M Q : ℕ}

/-- A unique strict minimum in the inner set, against all outer contenders. -/
def Good (I O : Finset (X × Fin H)) (f : X → Fin H → Fin Q) :=
  ∃ y ∈ I, ∀ z ∈ O, z ≠ y → f y.1 y.2 < f z.1 z.2

def bad (ε : ℝ) (I O : Finset (X × Fin H)) (f : X → Prio M H Q) :=
  ε*M < ((Finset.univ.filter fun i => ¬ Good I O (fun x => f x i)).card : ℝ)

theorem local_bad {I O : Finset (X × Fin H)} {S : Finset X}
    (sub : I ⊆ O) (support : ∀ z ∈ O, z.1 ∈ S) (ε : ℝ)
    {f g : X → Prio M H Q} (eq : Set.EqOn f g ↑S) :
    bad ε I O f ↔ bad ε I O g := by
  have h (i : Fin M) : Good I O (fun x => f x i) ↔ Good I O (fun x => g x i) := by
    constructor
    · rintro ⟨y,hy,k⟩
      refine ⟨y,hy,fun z hz e => ?_⟩
      dsimp only
      rw [← eq (support y (sub hy)),← eq (support z hz)]
      exact k z hz e
    · rintro ⟨y,hy,k⟩
      refine ⟨y,hy,fun z hz e => ?_⟩
      dsimp only
      rw [eq (support y (sub hy)),eq (support z hz)]
      exact k z hz e
  simp only [bad,h]

example [NeZero Q] : IsProbabilityMeasure (prioLaw M H Q) := inferInstance
example : MeasurableSingletonClass (Prio M H Q) := inferInstance

end Prio
end LampDimension
