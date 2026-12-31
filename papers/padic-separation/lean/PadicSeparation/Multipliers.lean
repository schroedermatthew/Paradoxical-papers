import PadicSeparation.Annuli
import PadicSeparation.Growth

/-! # §5. One exceptional set in ℚₚ for all nonnegative height exponents -/
noncomputable section
open MeasureTheory
namespace PadicSeparation
variable {p : ℕ} [Fact p.Prime] [MeasurableSpace ℤ_[p]] {μ : Measure ℤ_[p]}

/-- The same exceptional set serves every exponent a and the height
N¹², degree 2N bound in [A, §1]. -/
theorem other_multipliers (h : Estimates μ) :
    ∃ E : Set ℚ_[p], dimH E = 0 ∧ ∀ x ∉ E, x ≠ 0 →
      (∀ a : ℝ, 0 ≤ a → NLog (fun n => V a n (integralPart x))) ∧
      NLog (fun n => maxVal (2*n) (n^12) (integralPart x)) := by
  obtain ⟨A,d,g⟩ := common_exception_of_estimates h
  refine ⟨integralPart ⁻¹' A,Annuli.transfer d,?_⟩
  intro x hx _
  have fin := g (integralPart x) hx
  exact ⟨fun a ha => growth_of_finite (fin a ha),twelve_growth (fin 12 (by norm_num))⟩

end PadicSeparation
