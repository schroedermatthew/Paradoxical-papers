import Paper9.TowerFinal
import Paper9.WorldForward

/-! §10. Theorem H, including the Borel implication. -/
open MeasureTheory Set
namespace Paper9
open UniversalCase
namespace UniversalCase

theorem reverse (h : Two) : One := by
  intro G X _ _ _ _ _ _ _ _ _ _ _ a m _ free
  have b : Tower.Boundary G X := by
    intro μ p i g
    by_cases e : g = 1
    · simp [e]
    have c : IsClosed {x : X | g • x = x} := isClosed_eq (continuous_const_smul g) continuous_id
    exact measure_mono_null (frontier_subset_closure.trans c.closure_subset) (free μ p i g e)
  exact (theoremE' m b a).mpr (h _ _ a)

end UniversalCase

theorem theoremH : UniversalCase.One ↔ UniversalCase.Two :=
  ⟨UniversalCase.forward,UniversalCase.reverse⟩

theorem theoremH_weiss (h : UniversalCase.One) : UniversalCase.Weiss :=
  UniversalCase.borel (theoremH.mp h)

end Paper9
