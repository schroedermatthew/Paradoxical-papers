import Mathlib.MeasureTheory.Integral.IntegrableOn
import Paper7.BarrierLaw

/-! # Paper 7, §12.3. The balance identity for an arbitrary bounded observable -/

open MeasureTheory
namespace Paper7.Barrier

/-- Extend a directed edge quantity by zero on absent and exterior colors
and whenever the root is at the wrong end. Rerooting takes the incoming
test at the new root to the outgoing test at the old one. -/
theorem edge_balance {Ω C : Type} [MeasurableSpace Ω] [Fintype C]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (turn : C → Ω → Ω)
    (stationary : ∀ c, MeasurePreserving (turn c) μ μ)
    (incoming outgoing : C → Ω → ℝ)
    (meas : ∀ c, Measurable (incoming c))
    (bounded : ∃ B, ∀ c x, ‖incoming c x‖ ≤ B)
    (cross : ∀ c x, incoming c (turn c x) = outgoing c x) :
    (∫ x, ∑ c, incoming c x ∂μ) = ∫ x, ∑ c, outgoing c x ∂μ := by
  obtain ⟨B,b⟩ := bounded
  have hi (c) : Integrable (incoming c) μ :=
    Integrable.of_bound (meas c).aestronglyMeasurable B (Filter.Eventually.of_forall (b c))
  have ho (c) : Integrable (outgoing c) μ := by
    have e : outgoing c = incoming c ∘ turn c := (funext (cross c)).symm
    rw [e]
    exact Integrable.of_bound ((meas c).comp (stationary c).measurable).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x => b c (turn c x))
  rw [integral_finsetSum _ (fun c _ => hi c), integral_finsetSum _ (fun c _ => ho c)]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e := integral_map (stationary c).measurable.aemeasurable
    (f := incoming c) (by rw [(stationary c).map_eq]; exact (hi c).aestronglyMeasurable)
  rw [(stationary c).map_eq] at e
  simpa only [cross] using e

end Paper7.Barrier
