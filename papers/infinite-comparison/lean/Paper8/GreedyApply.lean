import Paper8.Greedy
import Paper8.SubgroupFinish
import Paper8.TowerLifts
import Paper8.LocalKernel

/-! §§4.1–4.2. Lemma 1 for a single target label, and for one source
with quotient labels. The first proves Theorem A(b). The second gives
one labeled cover of the entire space for a locally finite kernel. -/

open Finset
open scoped Classical Pointwise
namespace Paper8
variable {G Q X : Type} [Group G] [Group Q] [MetricSpace X] [CompactSpace X]
    [MulAction G X] [ContinuousConstSMul G X]

theorem same_label_diffs {J : Type} (D : Finset G) (i j : J) :
    Greedy.diffs (fun _ => D) (fun _ _ => ()) i j = D⁻¹ * D := by
  ext g
  rw [Greedy.mem_diffs,mem_mul]
  constructor
  · rintro ⟨d,hd,b,hb,_,rfl⟩
    exact ⟨d⁻¹,by simpa using hd,b,hb,rfl⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    obtain ⟨d,hd,rfl⟩ := mem_inv.mp ha
    exact ⟨d,hd,b,hb,rfl,rfl⟩

/-- Theorem A(b). The comparison conclusion follows without a separate
assumption excluding invariant probabilities. -/
theorem theoremA_b [Nonempty X] (h : SubgroupTowers G)
    (hm : MulAction.IsMinimal G X) (ha : TopologicallyAmenable G X)
    {V : Set X} (hv : IsOpen V) (hne : V.Nonempty) : Compares G V := by
  refine theoremA_b_of_greedy ?_ h hm ha hv hne
  intro p A U D C V hA hU sub hc ho hco cnt
  apply lemma1 _ _ hA hU sub hc ho hco
  intro j x _
  simpa only [same_label_diffs] using cnt x

omit [CompactSpace X] in
theorem quotient_cover (π : G →* Q) {E : Finset Q} {D : Finset G}
    {A U C O : Set X} (hA : IsCompact A) (hU : IsOpen U) (sub : A ⊆ U)
    (hc : IsCompact C) (ho : IsOpen O) (hco : C ⊆ O)
    (labels : ∀ d ∈ D, π d ∈ E)
    (cnt : ∀ x ∈ A, ((kernelDiff π D).filter fun g => g • x ∈ U).card <
      (D.filter fun d => d • x ∈ C).card) : HasLabeledCover π E A O := by
  have pieces : Greedy.Pieces (fun _ : Unit => D) (fun _ => π)
      (fun _ => A) (fun _ => U) O := by
    apply lemma1 _ _ (fun _ => hA) (fun _ => hU) (fun _ => sub) hc ho hco
    rintro ⟨⟩ x hx
    rw [Fintype.sum_unique]
    exact cnt x hx
  obtain ⟨W,hw,cover,sep⟩ := pieces
  refine ⟨⟨D,inferInstance,fun d => W () d.val,Subtype.val,
    fun d => (hw () d.val d.property).1,?_,
    fun d => (hw () d.val d.property).2.2,fun d => labels d.val d.property,?_⟩⟩
  · intro x hx
    obtain ⟨d,hd,he⟩ := cover () x hx
    exact ⟨⟨d,hd⟩,he⟩
  · intro a b x y hx hy hl he
    exact Subtype.ext (sep () _ a.property () _ b.property hl x hx y hy he).2

theorem local_cover [Infinite Q] [Nonempty X] (π : G →* Q)
    (hs : Function.Surjective π) (hk : LocalKernel π) (hm : MulAction.IsMinimal G X)
    {O : Set X} (ho : IsOpen O) (hne : O.Nonempty) :
    ∃ E : Finset Q, HasLabeledCover π E Set.univ O := by
  obtain ⟨C,F,hc,hco,hf⟩ := compact_return hm ho hne
  obtain ⟨D,hD⟩ := local_kernel_count π hs hk hf
  refine ⟨D.image π,quotient_cover π (D := D) isCompact_univ isOpen_univ
    Set.Subset.rfl hc ho hco (fun _ hd => mem_image_of_mem _ hd) ?_⟩
  intro x _
  have bound (U : Set X) :
      ((kernelDiff π D).filter fun g => g • x ∈ U).card ≤ (kernelDiff π D).card :=
    card_filter_le _ _
  exact (bound Set.univ).trans_lt (hD x)

end Paper8
