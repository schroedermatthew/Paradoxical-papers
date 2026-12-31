import PadicSeparation.FactorCount
import PadicSeparation.Discriminants
import PadicSeparation.Multipliers

/-! §§1, 4 and 5. Combine the count, root and covering arguments for Haar probability. -/
open MeasureTheory
open scoped ENNReal
namespace PadicSeparation
variable {p : ℕ} [Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
variable (μ : Measure ℤ_[p]) [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
include μ

theorem estimates : Estimates μ :=
  estimates_of_inputs μ (fun _ ha => lemma2 ha) (fun a _ => discriminants p a)

theorem theorem1 :
    (∀ᵐ x ∂μ, ∀ a : ℝ, 0 ≤ a → ENNReal.ofReal a ≤ L a x ∧ L a x ≤ ENNReal.ofReal (2*a+2)) ∧
    (∀ a c : ℝ, 0 ≤ a → 2*a+2 < c →
      dimH {x : ℤ_[p] | ENNReal.ofReal c ≤ L a x} ≤ ENNReal.ofReal ((a+1)/(c-a-1))) ∧
    ∃ E : Set ℤ_[p], dimH E = 0 ∧ ∀ x ∉ E, ∀ a : ℝ, 0 ≤ a → L a x ≠ ∞ :=
  ⟨simultaneous_of_estimates (estimates μ),fun _ _ => dimension_of_estimates (estimates μ),
    common_exception_of_estimates (estimates μ)⟩

theorem corollary6 :
    (∀ᵐ x ∂μ, ∀ u : ℤ_[p]ˣ, u.val = x → precisionRate u ≤ 8) ∧
    ∀ c : ℝ, 8 < c →
      dimH {x : ℤ_[p] | ∃ u : ℤ_[p]ˣ, u.val = x ∧ ENNReal.ofReal c ≤ precisionRate u} ≤
        ENNReal.ofReal (4/(c-4)) :=
  corollary6_of_estimates (estimates μ)

theorem multipliers :
    ∃ E : Set ℚ_[p], dimH E = 0 ∧ ∀ x ∉ E, x ≠ 0 →
      (∀ a : ℝ, 0 ≤ a → NLog (fun n => V a n (integralPart x))) ∧
      NLog (fun n => maxVal (2*n) (n^12) (integralPart x)) :=
  other_multipliers (estimates μ)

end PadicSeparation
