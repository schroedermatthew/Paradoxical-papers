import Paper6.BaseCases
import Paper6.BaseObservations
import Paper6.BaseEstimates

/-! # The common base and its approximations, §§2–3

The theorem `base` chooses one subgroup and one decreasing sequence of
actions. Both the product tests of Case I and the finite modifications
of Case II are available on the same approximations.
-/

namespace Paper6.Base
open Paper5 Paper5.Reduction Paper1 TopologicalSpace Set Filter
variable {Γ : Type} [Group Γ]

/-- Finite-valued continuous tests can be chosen after the two points.
On an array space this includes the restriction to any finite coordinates. -/
theorem FiniteChanges.tests {X : Type} [TopologicalSpace X] [MulAction Γ X]
    (h : FiniteChanges Γ X) (U V : Set X) (hu : IsClopen U) (hv : IsClopen V)
    (hu' : U.Nonempty) (hv' : V.Nonempty) :
    ∃ x ∈ U, ∃ y ∈ V, ∀ (D : Type) [Finite D] [TopologicalSpace D] [DiscreteTopology D]
      (f : C(X,D)), ∀ᶠ g : Γ in cofinite, f (g⁻¹ • x) = f (g⁻¹ • y) := by
  obtain ⟨x,hx,y,hy,e⟩ := h U V hu hv hu' hv'
  refine ⟨x,hx,y,hy,?_⟩
  intro D _ _ _ f
  have all (d : D) := e _ ((isClopen_discrete {d}).preimage f.continuous)
  filter_upwards [eventually_all.mpr all] with g hg
  exact ((hg (f (g⁻¹ • x))).mp rfl : f (g⁻¹ • y) = f (g⁻¹ • x)).symm

/-- All the properties of §3, with the subgroup chosen as in §2.3.
The index zero is allowed in the statement about the approximations. -/
theorem base [Countable Γ] (h : ¬IsAmenable Γ) :
    ∃ (H : Subgroup Γ) (W : Type) (_ : TopologicalSpace W) (_ : CompactSpace W)
      (_ : MetrizableSpace W) (_ : ZeroDimensionalSpace W) (_ : MulAction Γ W)
      (_ : ContinuousConstSMul Γ W) (X : SubMulAction Γ W) (Y : ℕ → SubMulAction Γ W),
      ¬IsAmenable H ∧
      ((∃ φ : FreeGroup Bool →* Γ, Function.Injective φ ∧ H = φ.range) ∨
        (NoFree Γ ∧ OneEnd H ∧ ∃ S, CommonSteps H S)) ∧
      IsFreeAction Γ W ∧ (∀ n, IsClosed (Y n : Set W)) ∧
      (∀ n, (Y (n+1) : Set W) ⊆ (Y n : Set W)) ∧
      (X : Set W) = ⋂ n, (Y n : Set W) ∧
      IsCantor X ∧ IsFreeAction Γ X ∧ MulAction.IsMinimal Γ X ∧
      ¬HasInvariantProbability H X ∧ ¬HasInvariantProbability Γ X ∧
      (ExactGroup.{0,0} Γ → TopologicallyAmenable Γ X) ∧
      period Γ X = 0 ∧ Preserves Γ X ∧
      ∀ n, (Y n : Set W).Nonempty ∧ IsFreeAction Γ (Y n) ∧
        period Γ (Y n) = 0 ∧ Preserves Γ (Y n) ∧ FiniteChanges Γ (Y n) := by
  obtain ⟨H,hH,cases⟩ := subgroup_choice h
  obtain ⟨W,t,c,m,z,a,u,X,Y,free,hc,hd,hl,cant,fr,hm,hp,ha,h0,px,py⟩ := minimal_base H hH
  refine ⟨H,W,t,c,m,z,a,u,X,Y,hH,cases,free,hc,hd,hl,cant,fr,hm,hp,?_,ha,h0,px,?_⟩
  · rintro ⟨μ,hμ,hi⟩
    exact hp ⟨μ,hμ,fun g => hi g.val⟩
  · intro n
    obtain ⟨x⟩ := cant.nonempty
    have hx : x.val ∈ (X : Set W) := x.property
    rw [hl] at hx
    exact ⟨⟨x.val,mem_iInter.mp hx n⟩,fun g y e => free g y.val (congrArg Subtype.val e),py n⟩

end Paper6.Base
