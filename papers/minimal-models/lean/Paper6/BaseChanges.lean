import Paper6.BaseInput

/-! # Finite changes at the approximations in §3.4 -/

noncomputable section
namespace Paper6.Base
open Set Topology TopologicalSpace Filter Paper5 Paper5.Insert Paper5.AmenableModel

/-- Property (iii), using relative clopens as finite tests. -/
def FiniteChanges (Γ X : Type) [Group Γ] [TopologicalSpace X] [MulAction Γ X] : Prop :=
  ∀ U V : Set X, IsClopen U → IsClopen V → U.Nonempty → V.Nonempty →
    ∃ x ∈ U, ∃ y ∈ V, ∀ O : Set X, IsClopen O →
      ∀ᶠ g : Γ in Filter.cofinite, (g⁻¹ • x ∈ O ↔ g⁻¹ • y ∈ O)

end Paper6.Base
