import Paper5.GroveBalance
import Paper5.GroveLinks

/-! # The descent statement for a finite family of layers -/

noncomputable section
namespace Paper5.Grove.Family

variable {Γ X L : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]

def Descends (F : Family Γ X L) [ContinuousConstSMul Γ X] [Fintype L] : Prop :=
  ∀ c : C(X,ℤ), (c.comp F.stopProj).comp F.includeWhole ∈ differences Γ _ →
    ∃ a : V Γ L → C(X,ℤ), (∀ g : Γ, ∀ x v, a (g • v) (g • x) = a v x) ∧
      (∀ x v, ¬ F.active x v → a v x = 0) ∧
      (∀ x v w, F.Linked x v w → a w x = a v x) ∧
      c - ∑ l, a (V.mk 1 l) * F.rank (V.mk 1 l) ∈ differences Γ _

end Paper5.Grove.Family
