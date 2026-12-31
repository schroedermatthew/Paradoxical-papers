import LampDimension.LogBound
import LampDimension.UpperCover
import LampDimension.HorizontalBlocks

/-! # Theorems A and B (upper bound), with an absolute constant for all actions -/

open LampSpeed.Phase
namespace LampDimension
open Bernoulli Routes

/-- Theorem A. Most indices protect the entire ball and read every height correctly. -/
theorem theoremA :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MulAction W X] [MeasurableSpace X]
      [StandardBorelSpace X] [MeasurableConstSMul W X],
      (∀ x : X, ∀ g : W, g • x = x → g.height = 0) → ConclusionA X C := by
  obtain ⟨C, pos, all⟩ := Routes.uniform
  refine ⟨C, pos, ?_⟩
  intro X _ _ _ _ stab
  exact all X (fun m R => Horizontal.blocks (X := X) m R) stab

/-- The upper bound of Theorem B, with Borel domains. -/
theorem theoremB_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MulAction W X] [MeasurableSpace X]
      [StandardBorelSpace X] [MeasurableConstSMul W X],
      (∀ x : X, ∀ g : W, g • x = x → g.height = 0) → ConclusionB X C := by
  obtain ⟨C, pos, all⟩ := theoremA
  refine ⟨16*C, by positivity, ?_⟩
  intro X _ _ _ _ stab
  exact Routes.specialize pos (all X stab)

/-- Theorem B. The upper bound is uniform in the action. On nonempty free
actions both lower bounds apply even to covers without measurability. -/
theorem theoremB :
    (∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MulAction W X] [MeasurableSpace X]
      [StandardBorelSpace X] [MeasurableConstSMul W X],
      (∀ x : X, ∀ g : W, g • x = x → g.height = 0) → ConclusionB X C) ∧
    ∀ (X : Type) [MulAction W X] [Nonempty X],
      (∀ x : X, ∀ g : W, g • x = x → g = 1) →
      ∀ (s : ℕ) (D : ℝ) (ι : Type) [Fintype ι], 0 < s → 0 ≤ D →
        Cover s D X ι →
        (s+2)/3+1 ≤ Fintype.card ι ∧
        (1/600000:ℝ)*s^2 / Real.log (2*(Fintype.card ι:ℝ))^2 ≤ D+s/2 := by
  refine ⟨theoremB_upper, ?_⟩
  intro X _ _ free s D ι _ hs hd cover
  obtain ⟨x⟩ := ‹Nonempty X›
  exact theoremB_lower x (free x) cover hs hd

end LampDimension
