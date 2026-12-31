import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Random probability weights. We number rows and times from zero.
Tightness uses the complementary initial segment of the probability vector. -/

open MeasureTheory
namespace InvariantSampling

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]

structure Scheme (E : Setoid X) (μ : Measure Ω) where
  w : ℕ → ℕ → Ω → X → ℝ
  measurable : ∀ k j, Measurable (Function.uncurry (w k j))
  nonneg : ∀ k j ω x, 0 ≤ w k j ω x
  total : ∀ k ω x, HasSum (fun j => w k j ω x) 1
  tight : ∀ (k : ℕ) (x : X) (ε : ℝ), 0 < ε → ∃ J : ℕ, ∀ z, E.r x z →
    1 - ε < ∑ j ∈ Finset.range J, ∫ ω, w k j ω z ∂μ

end InvariantSampling
