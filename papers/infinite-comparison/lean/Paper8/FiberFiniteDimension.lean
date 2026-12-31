import Mathlib.Data.Set.Card.Arithmetic
import Paper8.FiberDimensionBridge
import Paper8.FiberLemma
import Paper8.FiberReduction

/-! §8.6, last remark. A finite family of translates of the interior
of one compact member covers the minimal space. Refining a common
cover for all these moves gives an explicit multiplicity bound. -/

open Set
namespace Paper8.Fiber
variable {X G : Type} [MetricSpace X] {d : ℕ}

/-- Pass from ambient refinements of the full set to ordinary finite
open covers of the space itself. -/
theorem DimLE.whole (hd : DimLE (univ : Set X) d) : CoveringDimLE X d := by
  intro I fi U op cov
  obtain ⟨J,fj,W,a,hw,cw,sub,mult⟩ := hd I U op (fun x _ => mem_iUnion.mpr (cov x))
  exact ⟨J,fj,W,hw,fun x => mem_iUnion.mp (cw (mem_univ x)),fun j => ⟨a j,sub j⟩,
    fun x => mult x (mem_univ x)⟩

/-- Compactness reduces arbitrary covers of the full set to the finite
ones in the definition of covering dimension. -/
theorem CoveringDimLE.whole [CompactSpace X] (hd : CoveringDimLE X d) :
    DimLE (univ : Set X) d := by
  intro I U op cov
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover U op cov
  have c (x : X) : ∃ a : F, x ∈ U a.val := by
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hF (mem_univ x))
    exact ⟨⟨i,hi⟩,hx⟩
  obtain ⟨J,fj,W,hw,cw,sub,mult⟩ := hd F (fun i => U i.val) (fun i => op i.val) c
  choose a ha using sub
  exact ⟨J,fj,W,fun j => (a j).val,hw,fun x _ => mem_iUnion.mpr (cw x),ha,fun x _ => mult x⟩

variable [Group G] [MulAction G X] [ContinuousConstSMul G X]

/-- A finite return cover of the interior lifts a dimension bound
from one member. A common refinement before translating back keeps
the same index set for every move. -/
theorem DimLE.return_cover {K : Set X} (hd : DimLE K d) {D : Finset G}
    (hD : ReturnCover D (interior K)) :
    DimLE (univ : Set X) (D.card * (d+1) - 1) := by
  classical
  intro I U op cov
  let A (b : D → I) := ⋂ a : D, (fun x : X => a.val⁻¹ • x) ⁻¹' U (b a)
  have ho (b) : IsOpen (A b) := isOpen_iInter_of_finite fun a =>
    (op (b a)).preimage (continuous_const_smul _)
  have hc : K ⊆ ⋃ b, A b := by
    intro x _
    choose b hb using fun a : D => mem_iUnion.mp (cov (mem_univ (a.val⁻¹ • x)))
    exact mem_iUnion.mpr ⟨b,mem_iInter.mpr hb⟩
  obtain ⟨J,fj,W,b,hw,cw,sub,mult⟩ := hd (D → I) A ho hc
  let R (p : D × J) := (fun x : X => p.1.val • x) ⁻¹' (interior K ∩ W p.2)
  refine ⟨D × J,inferInstance,R,fun p => b p.2 p.1,fun p =>
    (isOpen_interior.inter (hw _)).preimage (continuous_const_smul _),?_,?_,?_⟩
  · intro x _
    obtain ⟨a,ha,hx⟩ := hD x
    obtain ⟨j,hj⟩ := mem_iUnion.mp (cw (interior_subset hx))
    exact mem_iUnion.mpr ⟨(⟨a,ha⟩,j),hx,hj⟩
  · intro p x hx
    have h : p.1.val⁻¹ • p.1.val • x ∈ U (b p.2 p.1) :=
      mem_iInter.mp (sub p.2 hx.2) p.1
    rwa [inv_smul_smul] at h
  · intro x _
    let T (a : D) := {j | x ∈ R (a,j)}
    let B (a : D) := Prod.mk a '' T a
    have bound (a : D) : (B a).encard ≤ ↑(d+1) := by
      apply le_trans (encard_image_le (Prod.mk a) (T a))
      by_cases h : a.val • x ∈ interior K
      · have subT : T a ⊆ {j | a.val • x ∈ W j} := fun _ hm => hm.2
        exact (encard_mono subT).trans (mult _ (interior_subset h))
      · have emp : T a = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hm => h hm.1
        rw [emp,encard_empty]
        exact zero_le
    have subB : {p | x ∈ R p} ⊆ ⋃ a, B a := fun p hp =>
      mem_iUnion.mpr ⟨p.1,p.2,hp,rfl⟩
    refine (encard_mono subB).trans ((encard_iUnion_le_of_fintype B).trans
      ((Finset.sum_le_sum (fun a _ => bound a)).trans ?_))
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,← Nat.cast_mul]
    exact Nat.cast_le.mpr (by omega)

variable [CompactSpace X] [Nonempty X]

/-- Last paragraph of §8.6. In a compact minimal space a countable
cover by compact finite-dimensional sets forces finite dimension. -/
theorem CountableDim.finite (hc : CountableDim (univ : Set X))
    (hm : MulAction.IsMinimal G X) : ∃ d, DimLE (univ : Set X) d := by
  obtain ⟨K,d,cover,h⟩ := hc
  obtain ⟨n,hn⟩ := nonempty_interior_of_iUnion_of_closed
    (fun n => (h n).1.isClosed) cover.symm
  obtain ⟨D,hD⟩ := exists_return_cover ((minimal_iff_hits G X).mp hm) isOpen_interior hn
  exact ⟨_,(h n).2.return_cover hD⟩

theorem countableDim_iff_finite (hm : MulAction.IsMinimal G X) :
    CountableDim (univ : Set X) ↔ ∃ d, CoveringDimLE X d := by
  constructor
  · intro h
    obtain ⟨d,hd⟩ := h.finite hm
    exact ⟨d,hd.whole⟩
  · rintro ⟨d,hd⟩
    exact ⟨fun _ => univ,fun _ => d,(iUnion_const _).symm,
      fun _ => ⟨isCompact_univ,hd.whole⟩⟩

end Paper8.Fiber
