import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Integral.Prod

/-! Section 3. The independent sequence of steps and the evolution on its
product with the original probability space. The first n steps retain their
product law, independently of the initial point. -/

open MeasureTheory Filter Set
noncomputable section
namespace LampSpeed.Walk

variable {I X : Type} [MeasurableSpace I] [MeasurableSpace X]
  (μ : Measure X) (ν : Measure I) [IsProbabilityMeasure ν]

abbrev iid := Measure.infinitePi (fun _ : ℕ => ν)
abbrev law := μ.prod (iid ν)

def skew (T : I → X → X) (p : X × (ℕ → I)) : X × (ℕ → I) :=
  (T (p.2 0) p.1, fun n => p.2 (n+1))

theorem first_steps [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (fun p : X × (ℕ → I) => (p.1, fun i : Fin n => p.2 i.val))
      (law μ ν) (μ.prod (Measure.pi fun _ : Fin n => ν)) := by
  have hp : MeasurePreserving (fun w : ℕ → I => fun i : Fin n => w i.val) (iid ν)
      (Measure.pi fun _ : Fin n => ν) := by
    refine ⟨by fun_prop, ?_⟩
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin n => i.val)
      (P := fun _ : ℕ => ν) Fin.val_injective
  exact (MeasurePreserving.id μ).prod hp

end LampSpeed.Walk
