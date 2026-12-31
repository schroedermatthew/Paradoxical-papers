import Paper7.BarrierSection

/-! # Paper 7, §13.2. Finite-depth pieces specified by their terminal words -/

noncomputable section
open Paper7.Barrier Paper7.Threshold Set
namespace Paper7.TreeGame.Garden

def Leaves {q : ℕ} (U : Set (List (Fin q))) :=
  ∀ u ∈ U, ∀ v ∈ U, List.IsPrefix u v → u = v

end Paper7.TreeGame.Garden
