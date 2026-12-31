import Paper5.ReductionTheorem
import Paper5.ColorFlowLimit

/-!
# Finite stages in Sections 12–14

A stage consists of a closed invariant space of flows with the requisite
divisibility after product with the free factor. To advance one stage
it suffices to force a return to one prescribed clopen set. The hit
times need not be uniform in this formulation.
-/

namespace Paper5.Reduction

open TopologicalSpace Paper1

variable {G Z : Type} [Group G] [TopologicalSpace Z] [MulAction G Z]
  [ContinuousConstSMul G Z] {S : Finset G} {k : ℕ} {M : ℤ}

abbrev Space (S : Finset G) (k : ℕ) (M : ℤ) := FlowSpace S (k : ℤ) M

abbrev Stage (S : Finset G) (k : ℕ) (M : ℤ) := SubMulAction G (Space S k M)

def Advances (Y : Set (Stage S k M)) : Prop :=
  ∀ A ∈ Y, ∀ O : Set (Space S k M), IsClopen O → (O ∩ (A : Set (Space S k M))).Nonempty →
    ∃ B ∈ Y, (B : Set (Space S k M)) ⊆ (A : Set (Space S k M)) ∧ ∀ x ∈ (B : Set (Space S k M)), ∃ g : G, g⁻¹ • x ∈ O

def Retains (Z : Type) [TopologicalSpace Z] [MulAction G Z] [ContinuousConstSMul G Z]
    (Y : Set (Stage S k M)) : Prop :=
  Y.Nonempty ∧ Advances Y ∧ ∀ A ∈ Y, IsClosed (A : Set (Space S k M)) ∧
    (A : Set (Space S k M)).Nonempty ∧ k ∣ period G (A × Z)

variable [Countable G] [Nonempty Z] [CompactSpace Z] [MetrizableSpace Z] [ZeroDimensionalSpace Z]

omit [Nonempty Z] in
/-- The limit in §12.4 is itself a minimal space of flows, contained
in a retained stage. In particular every constraint common to the
stages, such as the bit condition of §13, holds on the limit. -/
theorem retained_limit (symm : ∀ s ∈ S, s⁻¹ ∈ S)
    {Y : Set (Stage S k M)} (h : Retains Z Y) :
    ∃ X : Stage S k M, IsClosed (X : Set (Space S k M)) ∧ Nonempty X ∧
      MulAction.IsMinimal G X ∧ period G X = k ∧ period G (X × Z) = k ∧
      ∃ A ∈ Y, (X : Set (Space S k M)) ⊆ (A : Set (Space S k M)) := by
  obtain ⟨⟨A,ha⟩,step,valid⟩ := h
  let F := fun i : Y => i.val
  have closed (i : Y) : IsClosed (F i : Set (Space S k M)) := (valid _ i.property).1
  have ne (i : Y) : (F i : Set (Space S k M)).Nonempty := (valid _ i.property).2.1
  have next (i : Y) (O : Set (Space S k M)) (ho : IsClopen O)
      (meet : (O ∩ (F i : Set (Space S k M))).Nonempty) :
      ∃ j : Y, (F j : Set (Space S k M)) ⊆ (F i : Set (Space S k M)) ∧ ∀ x ∈ (F j : Set (Space S k M)), ∃ g : G, g⁻¹ • x ∈ O := by
    obtain ⟨B,hb,hs,hx⟩ := step i.val i.property O ho meet
    exact ⟨⟨B,hb⟩,hs,hx⟩
  obtain ⟨a,X,_,dec,lim,xn,xc,xm⟩ := Insert.minimal_chain (⟨A,ha⟩ : Y) F closed ne next
  obtain ⟨p,q⟩ := FlowSpace.retained_periods (X := X) (Y := fun n => F (a n)) (Z := Z)
    symm (fun _ => closed _) dec lim (fun n => (valid _ (a n).property).2.2)
  refine ⟨X,xc,xn.to_subtype,xm,p,q,F (a 0),(a 0).property,?_⟩
  rw [lim]
  exact Set.iInter_subset _ 0

theorem from_stages (hf : IsFreeAction G Z) (symm : ∀ s ∈ S, s⁻¹ ∈ S)
    {Y : Set (Stage S k M)} (h : Retains Z Y) : BasePair G k := by
  obtain ⟨X,xc,xn,xm,p,q,_⟩ := retained_limit symm h
  let _ : CompactSpace X := isCompact_iff_compactSpace.mp xc.isCompact
  let _ : MetrizableSpace X := (Topology.IsEmbedding.subtypeVal (p := fun w => w ∈ X)).metrizableSpace
  exact ⟨X,inferInstance,xn,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,Z,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,xm,hf,p,q⟩

omit [Countable G] [Nonempty Z] [CompactSpace Z] [MetrizableSpace Z] [ZeroDimensionalSpace Z] in
theorem stage_dvd (hp : period G Z = k) {A : Stage S k M}
    (p : C(Z,A)) (he : ∀ (g : G) z, p (g • z) = g • p z) :
    k ∣ period G (A × Z) := by
  apply (dvd_of_eq hp.symm).trans
  let r : C(Z,A × Z) := ⟨fun z => (p z,z),p.continuous.prodMk continuous_id⟩
  exact period_dvd_of_map r (fun g z => Prod.ext (he g z) rfl)

end Paper5.Reduction
