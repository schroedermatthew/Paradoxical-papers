import Paper5.BoundaryPeriodOne
import Paper5.AmenableCases

/-! # §§1 and 9. The subsystem and product identifications -/

open Paper5 Paper1 TopologicalSpace
namespace Paper5.Printed

-- The argument for infinite amenable groups by taking a subsystem, line 86.
theorem amenable_subsystem (Γ : Type) [Group Γ] [Countable Γ] [Infinite Γ] (ha : Paper1.IsAmenable Γ) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : IsCantor X)
      (_ : MulAction Γ X) (_ : ContinuousConstSMul Γ X),
      IsFreeAction Γ X ∧ MulAction.IsMinimal Γ X ∧ period Γ X = 0 := by
  obtain ⟨X,t,c,a,u,hf,_⟩ := rational_free_charge Γ
  obtain ⟨M, hc, hn, hm⟩ := exists_minimal_subset (Γ := Γ) (Y := X)
  let _ : CompactSpace M := isCompact_iff_compactSpace.mp hc.isCompact
  let _ : MetrizableSpace M := (Topology.IsEmbedding.subtypeVal (p := fun x => x ∈ M)).metrizableSpace
  let _ : Nonempty M := hn.to_subtype
  have free : IsFreeAction Γ M := fun g x e => hf g x.val (congrArg Subtype.val e)
  exact ⟨M, inferInstance, PeriodOne.cantor_of_free_minimal free, inferInstance,
    inferInstance, free, hm, infinite_period_of_amenable ha⟩

-- Explicit inverse to the product rearrangement following FixedGrove.identify, line 845.
theorem rearrangement {Γ A B C D Y : Type} [Group Γ]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [TopologicalSpace D] [TopologicalSpace Y]
    [MulAction Γ A] [MulAction Γ B] [MulAction Γ C] [MulAction Γ D] [MulAction Γ Y] :
    ∃ e : ((((A × B) × C) × D) × Y) ≃ₜ (((A × (B × Y)) × C) × D),
      ∀ (g : Γ) z, e (g • z) = g • e z := by
  refine ⟨{
    toFun := fun z => (((z.1.1.1.1,(z.1.1.1.2,z.2)),z.1.1.2),z.1.2)
    invFun := fun z => ((((z.1.1.1,z.1.1.2.1),z.1.2),z.2),z.1.1.2.2)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop },fun _ _ => rfl⟩

end Paper5.Printed
