import LampQueries.Targets
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Prod

/-! # §4. Fix a seed without a strict error margin -/
open MeasureTheory
open scoped Classical
noncomputable section
namespace LampQueries

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem choose_seed (B : Set (Ω × X)) :
    ∃ ω, ν.real {x | (ω,x) ∈ B} ≤ (μ.prod ν).real B := by
  let A := toMeasurable (μ.prod ν) B
  have m : MeasurableSet A := measurableSet_toMeasurable _ _
  let f := A.indicator (fun _ => (1:ℝ))
  have int : Integrable f (μ.prod ν) := (integrable_const 1).indicator m
  obtain ⟨ω,h⟩ := exists_le_integral int.integral_prod_left
  rw [← integral_prod _ int] at h
  have avg : (∫ z, f z ∂μ.prod ν) = (μ.prod ν).real B := by
    rw [integral_indicator m,setIntegral_const,smul_eq_mul,mul_one,measureReal_def,
      measureReal_def]
    exact congrArg ENNReal.toReal (measure_toMeasurable B)
  rw [avg] at h
  refine ⟨ω,le_trans ?_ h⟩
  let C := {x | (ω,x) ∈ A}
  have mc : MeasurableSet C := (measurable_const.prodMk measurable_id) m
  have e : (fun x => f (ω,x)) = C.indicator (fun _ => (1:ℝ)) := rfl
  rw [e,integral_indicator mc,setIntegral_const,smul_eq_mul,mul_one]
  exact measureReal_mono fun x hx => subset_toMeasurable _ B hx

end LampQueries
