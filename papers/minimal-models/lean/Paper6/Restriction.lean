import Mathlib.Algebra.Group.Action.Sum
import Paper6.Main

/-! # A caution about choosing minimal subsystems (§1.3) -/

namespace Paper6.Examples
open Paper1 Paper5 Set Topology

/-- For two copies of the same disjoint union, choose opposite minimal
summands. The original identity map does not restrict to a map between
them. The right summand has period one and the whole space infinite period. -/
theorem restriction_example {Γ : Type} [Group Γ] [Countable Γ] (na : ¬IsAmenable Γ) :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y)
      (_ : MulAction Γ X) (_ : MulAction Γ Y) (_ : ContinuousConstSMul Γ X)
      (_ : ContinuousConstSMul Γ Y) (_ : ContinuousConstSMul Γ (X ⊕ Y)),
      IsCantor X ∧ IsCantor Y ∧ IsFreeAction Γ X ∧ IsFreeAction Γ Y ∧
      MulAction.IsMinimal Γ X ∧ MulAction.IsMinimal Γ Y ∧
      IsClosedEmbedding (Sum.inl : X → X ⊕ Y) ∧ IsClosedEmbedding (Sum.inr : Y → X ⊕ Y) ∧
      (∀ (g : Γ) x, Sum.inl (g • x) = g • (Sum.inl x : X ⊕ Y)) ∧
      (∀ (g : Γ) y, Sum.inr (g • y) = g • (Sum.inr y : X ⊕ Y)) ∧
      period Γ (X ⊕ Y) = 0 ∧ period Γ X = 0 ∧ period Γ Y = 1 ∧
      ¬MapsTo id (range (Sum.inl : X → X ⊕ Y)) (range Sum.inr) := by
  obtain ⟨R,_,_,_,Z,_,_,_,L,_,_,_,_,_,_,_,p,π,real,_⟩ := theoremB na
  obtain ⟨cx,fx,mx,hx,_⟩ := real.2.2.2.2.2.1 ∅
  obtain ⟨cy,fy,my,hy,_⟩ := real.2.2.2.2.2.1 {1}
  rw [rowGcd_empty] at hx
  rw [rowGcd_singleton] at hy
  let _ : ContinuousConstSMul Γ (L ∅ ⊕ L {1}) :=
    ⟨fun g => (continuous_const_smul g).sumMap (continuous_const_smul g)⟩
  refine ⟨L ∅,L {1},inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,cx,cy,fx,fy,mx,my,
    .inl,.inr,fun _ _ => rfl,fun _ _ => rfl,?_,hx,hy,?_⟩
  · have h := period_dvd_of_map (⟨Sum.inl,continuous_inl⟩ : C(L ∅,L ∅ ⊕ L {1}))
      (fun (_ : Γ) _ => rfl)
    rw [hx] at h
    exact zero_dvd_iff.mp h
  intro h
  obtain ⟨x⟩ := cx.nonempty
  obtain ⟨y,eq⟩ := h (mem_range_self x)
  exact Sum.inr_ne_inl eq

end Paper6.Examples
