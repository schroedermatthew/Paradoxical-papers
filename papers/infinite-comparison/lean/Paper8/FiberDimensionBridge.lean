import Paper8.FiberDimension
import Paper8.FiberModels

/-! §8.3. Check the ambient definition used for the approximation
against the finite open cover definition on the subspace itself. -/

open Set TopologicalSpace
namespace Paper8.Fiber

/-- Finite open covers of a space have finite open refinements of
multiplicity at most d+1. -/
def CoveringDimLE (X : Type) [TopologicalSpace X] (d : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] (U : I → Set X),
    (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
    ∃ (J : Type) (_ : Fintype J) (W : J → Set X),
      (∀ j, IsOpen (W j)) ∧ (∀ x, ∃ j, x ∈ W j) ∧
      (∀ j, ∃ i, W j ⊆ U i) ∧ ∀ x, {j | x ∈ W j}.encard ≤ ↑(d+1)

variable {P : Type} [TopologicalSpace P] {K : Set P} {d : ℕ}

theorem DimLE.relative (hd : DimLE K d) : CoveringDimLE K d := by
  intro I _ U op cov
  have lift (i : I) : ∃ V : Set P, IsOpen V ∧ (Subtype.val : K → P) ⁻¹' V = U i :=
    isOpen_induced_iff.mp (op i)
  choose V hv eq using lift
  have cover : K ⊆ ⋃ i, V i := by
    intro x hx
    obtain ⟨i,hi⟩ := cov ⟨x,hx⟩
    rw [← eq] at hi
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨J,fj,W,a,hw,cw,sub,mult⟩ := hd I V hv cover
  refine ⟨J,fj,fun j => Subtype.val ⁻¹' W j,
    fun j => (hw j).preimage continuous_subtypeVal,?_,?_,fun x => mult _ x.property⟩
  · intro x
    obtain ⟨j,hj⟩ := mem_iUnion.mp (cw x.property)
    exact ⟨j,hj⟩
  · intro j
    exact ⟨a j,by rw [← eq]; exact preimage_mono (sub j)⟩

theorem CoveringDimLE.ambient (hd : CoveringDimLE K d) (hc : IsCompact K) :
    DimLE K d := by
  intro I U op cov
  obtain ⟨F,hF⟩ := hc.elim_finite_subcover U op cov
  let A (i : F) := (Subtype.val : K → P) ⁻¹' U i.val
  have cover (x : K) : ∃ i, x ∈ A i := by
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hF x.property)
    exact ⟨⟨i,hi⟩,hx⟩
  obtain ⟨J,fj,W,hw,cw,sub,mult⟩ := hd F A
    (fun i => (op i.val).preimage continuous_subtypeVal) cover
  choose a ha using sub
  have lift (j : J) : ∃ V : Set P, IsOpen V ∧ (Subtype.val : K → P) ⁻¹' V = W j :=
    isOpen_induced_iff.mp (hw j)
  choose V hv eq using lift
  refine ⟨J,fj,fun j => V j ∩ U (a j).val,fun j => (a j).val,
    fun j => (hv j).inter (op _),?_,fun _ => inter_subset_right,?_⟩
  · intro x hx
    obtain ⟨j,hj⟩ := cw ⟨x,hx⟩
    refine mem_iUnion.mpr ⟨j,?_,ha j hj⟩
    rw [← eq] at hj
    exact hj
  · intro x hx
    apply le_trans (encard_mono _) (mult ⟨x,hx⟩)
    intro j hj
    change (⟨x,hx⟩ : K) ∈ W j
    rw [← eq]
    exact hj.1

theorem dimLE_iff (hc : IsCompact K) : DimLE K d ↔ CoveringDimLE K d :=
  ⟨DimLE.relative,fun hd => hd.ambient hc⟩

theorem dimLE_zero {X : Type} [MetricSpace X] [CompactSpace X] [ZeroDimensionalSpace X] :
    CoveringDimLE X 0 := by
  intro I _ U op cov
  obtain ⟨n,W,b,hw,cw,dis,sub⟩ := clopen_refinement U op cov
  refine ⟨Fin n,inferInstance,W,fun i => (hw i).2,cw,fun i => ⟨b i,sub i⟩,?_⟩
  intro x
  simpa only [Nat.zero_add,Nat.cast_one] using
    (show {i | x ∈ W i}.encard ≤ 1 from
      encard_le_one_iff.mpr fun i j hi hj => dis i j x hi hj)

end Paper8.Fiber
