import Paper9.AFDefs
import Mathlib.Topology.Perfect
import Mathlib.Topology.Homeomorph.Lemmas

/-! §4.3. The conclusion of the orbit realization theorem. -/

namespace Paper9

def SingleHomeomorphism {X : Type} [TopologicalSpace X] (R : X → X → Prop) : Prop :=
  ∃ h : X ≃ₜ X, ∀ x y, R x y ↔ ∃ n : ℤ, (h ^ n) x = y

end Paper9
