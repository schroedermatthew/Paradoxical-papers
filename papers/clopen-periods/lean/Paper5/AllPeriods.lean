import Paper5.TwoForestsModels
import Paper5.ReductionConclusion

/-!
# Theorem B, with no restrictions on torsion or subgroups

The lower bound is Proposition 8 applied to the forests of Proposition 9.
-/

namespace Paper5
open Arrows Paper1

variable {Γ : Type} [Group Γ] [Countable Γ]

/-- The common Borel family for every countable nonamenable group,
including the exact-group conclusion. -/
theorem theoremB (hg : ¬IsAmenable Γ) : Models Γ (fun k d => d = k) :=
  Arrows.build hg _ (fun _ => rfl)

/-- Only the recurrent stage constructions are needed for D. -/
theorem theoremD_from_stages (hg : ¬IsAmenable Γ) (free : Reduction.FreeStages Γ)
    (repair : Reduction.RepairStages Γ) (k : ℕ) :
    Reduction.Model Γ k ∧ (0 < k → Reduction.Subshift Γ k) :=
  Reduction.theoremD_of_stages hg (theoremB hg) free repair k

end Paper5
