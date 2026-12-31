import Mathlib.Topology.ShrinkingLemma
import Paper8.Subgroup
import Paper8.GreedyDefs
import Paper8.Invariant

/-! Section 4.1. Composing the moves from the greedy lemma with
the covering translates of the subgroup towers. -/

open Set
open scoped Classical Pointwise
noncomputable section
namespace Paper8

variable {G X : Type} [Group G] [MetricSpace X] [CompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X]

/-- A finite return cover still works after replacing the target
by a suitable compact subset chosen inside it. -/
theorem compact_return (hm : MulAction.IsMinimal G X)
    {V : Set X} (hv : IsOpen V) (hne : V.Nonempty) :
    ∃ (C : Set X) (F : Finset G), IsCompact C ∧ C ⊆ V ∧ ReturnCover F C := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨W,ho,hw,sub,hc⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton hv (singleton_subset_iff.mpr hx)
  have hits (y : X) (U : Set X) (hU : IsOpen U) (hne : U.Nonempty) :
      ∃ g : G, g • y ∈ U := by
    obtain ⟨_,⟨g,rfl⟩,hg⟩ := (MulAction.dense_orbit G y).exists_mem_open hU hne
    exact ⟨g,hg⟩
  obtain ⟨F,hF⟩ := exists_return_cover hits ho ⟨x,hw (mem_singleton _)⟩
  refine ⟨closure W,F,hc,sub,fun y => ?_⟩
  obtain ⟨f,hf,hy⟩ := hF y
  exact ⟨f,hf,subset_closure hy⟩

/-- Shrink the cover of the whole space before applying the moves qᵢ⁻¹.
The resulting compact sources lie inside the tested open sets. -/
private theorem compact_sources {p : ℕ} (q : Fin p → G) (U : Fin p → Set X)
    (ho : ∀ i, IsOpen (U i)) (cover : ∀ x : X, ∃ i, (q i)⁻¹ • x ∈ U i) :
    ∃ A : Fin p → Set X, (∀ i, IsCompact (A i)) ∧ (∀ i, A i ⊆ U i) ∧
      ∀ x : X, ∃ i, (q i)⁻¹ • x ∈ A i := by
  let W (i : Fin p) := (fun x : X => (q i)⁻¹ • x) ⁻¹' U i
  have hw (i) : IsOpen (W i) := (ho i).preimage (continuous_const_smul _)
  have hc : univ ⊆ ⋃ i, W i := fun x _ => mem_iUnion.mpr (cover x)
  obtain ⟨P,cov,closed,sub⟩ := exists_subset_iUnion_closed_subset isClosed_univ hw
    (fun _ _ => Set.toFinite _) hc
  refine ⟨fun i => (fun x : X => (q i)⁻¹ • x) '' P i,
    fun i => (closed i).isCompact.image (continuous_const_smul _), ?_, ?_⟩
  · rintro i _ ⟨x,hx,rfl⟩
    exact sub i hx
  · intro x
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cov (mem_univ x))
    exact ⟨i,x,hi,rfl⟩

/-- Theorem A(b) from the single-target instance of Lemma 1. The counting
argument does not require an assumption about invariant probabilities. -/
theorem theoremA_b_of_greedy [Nonempty X]
    (greedy : ∀ (p : ℕ) (A U : Fin p → Set X) (D : Finset G) (C V : Set X),
      (∀ i, IsCompact (A i)) → (∀ i, IsOpen (U i)) → (∀ i, A i ⊆ U i) →
      IsCompact C → IsOpen V → C ⊆ V →
      (∀ x : X, (∑ i : Fin p, ((D⁻¹ * D).filter fun g => g • x ∈ U i).card) <
        (D.filter fun d => d • x ∈ C).card) →
      Greedy.Pieces (fun _ : Fin p => D) (fun _ _ => ()) A U V)
    (h : SubgroupTowers G) (hm : MulAction.IsMinimal G X) (ha : TopologicallyAmenable G X)
    {V : Set X} (hv : IsOpen V) (hne : V.Nonempty) : Compares G V := by
  obtain ⟨C,F,hc,sub,hF⟩ := compact_return hm hv hne
  obtain ⟨p,q,U,D,ho,cover,ineq⟩ := subgroup_count h ha hF
  obtain ⟨A,hcA,hsub,hcov⟩ := compact_sources q U ho cover
  obtain ⟨W,hw,hit,sep⟩ := greedy p A U D C V hcA ho hsub hc hv sub ineq
  let P (i : Fin p × D) := (fun x : X => (q i.1)⁻¹ • x) ⁻¹' W i.1 i.2.val
  refine ⟨Fin p × D, inferInstance, P, fun i => i.2.val * (q i.1)⁻¹, ?_, ?_, ?_, ?_⟩
  · exact fun i => (hw i.1 _ i.2.property).1.preimage (continuous_const_smul _)
  · intro x
    obtain ⟨i,hi⟩ := hcov x
    obtain ⟨d,hd,hx⟩ := hit i _ hi
    exact ⟨(i,⟨d,hd⟩),hx⟩
  · intro i x hx
    rw [mul_smul]
    exact (hw i.1 _ i.2.property).2.2 _ hx
  · intro i j x y hx hy he
    rw [mul_smul,mul_smul] at he
    obtain ⟨e,f⟩ := sep i.1 _ i.2.property j.1 _ j.2.property rfl _ hx _ hy he
    exact Prod.ext e (Subtype.ext f)

end Paper8
