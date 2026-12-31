import Paper2.SignedCentral
import Paper2.SignedFamily

/-! The fixed terminal edges in §7.2. Each edge joins a point to its
copy. The copy is isolated before this step and has just one neighbor
after it, so no cycle can use the new edge. -/

noncomputable section
open Classical
namespace Paper2.Graph
open Named Cells Filling
variable {V I J K : Type*}

private theorem acyclic_of_leaves (G H : SimpleGraph V) (U : Set V)
    (hg : G.IsAcyclic) (ho : H.induce Uᶜ ≤ G.induce Uᶜ)
    (hl : ∀ x ∈ U, ∀ y z, H.Adj x y → H.Adj x z → y = z) : H.IsAcyclic := by
  intro x p hp
  have hc : ∀ y ∈ p.support, y ∈ Uᶜ := by
    intro y hy hu
    let q := p.rotate y hy
    have hq : q.IsCycle := hp.rotate hy
    exact hq.snd_ne_penultimate (hl y hu _ _
      (q.adj_snd hq.not_nil) (q.adj_penultimate hq.not_nil).symm)
  apply ((hg.induce Uᶜ).anti ho) (p.induce Uᶜ hc)
  apply SimpleGraph.Walk.IsCycle.of_map (f := (SimpleGraph.Embedding.induce _).toHom)
  simpa using hp

variable [TopologicalSpace V]

/-- Attach prescribed copies by their identifying homeomorphisms. The
orientation is always left to right, so either endpoint can be the copy.
On the copy side the displayed identification gives the unique neighbor. -/
theorem attach_copies (G : Graph V I) (hg : G.graph.IsAcyclic)
    (U : Set V) (hu : ∀ x ∈ U, ∀ i, x ∉ G.active i)
    {μ : K → Set V → ℚ} (hμ : ∀ k, ClopenCharge (μ k))
    (A B : J → Set V) (p : J → V) (w : J → K → ℚ) (hw : ∀ j k, w j k = 0)
    (ha : ∀ j, IsClopen (A j)) (hb : ∀ j, IsClopen (B j))
    (hl : ∀ j, A j ⊆ G.left) (hr : ∀ j, B j ⊆ G.leftᶜ)
    (hside : ∀ j, A j ⊆ U ∨ B j ⊆ U)
    (hone : ∀ x j k, x ∈ A j ∪ B j → x ∈ A k ∪ B k → j = k)
    (e : ∀ j, A j ≃ₜ B j)
    (he : ∀ j D, IsClopen D → value (vector μ) (A j) D = value (vector μ) (B j) (e j '' D)) :
    ∃ H : Graph V (I ⊕ J), SignedExtension G H μ A B p w ∧
      (∀ j (x : A j), H.turn (.inr j) x.val = (e j x).val) ∧
      ∀ j, ∀ x ∈ (A j ∪ B j) ∩ U, ∀ y, H.graph.Adj x y ↔ exchange (e j) x = y := by
  have hd j : Disjoint (A j) (B j) := Set.disjoint_left.mpr fun _ a b => hr j b (hl j a)
  let f j := swapMap (ha j) (hb j) (hd j) (e j)
  have go (j) {x} (hx : x ∈ A j) : f j x ∈ B j := by
    change exchange (e j) x ∈ B j
    rw [from_left _ ⟨x,hx⟩]
    exact (e j ⟨x,hx⟩).property
  have back (j) {x} (hx : x ∈ B j) : f j x ∈ A j := by
    change exchange (e j) x ∈ A j
    rw [from_right (hd j) _ ⟨x,hx⟩]
    exact ((e j).symm ⟨x,hx⟩).property
  have leaf (j) {x} (hx : x ∈ A j ∪ B j) : x ∈ U ∨ f j x ∈ U := by
    rcases hside j with h | h
    · exact hx.elim (fun a => .inl (h a)) (fun b => .inr (h (back j b)))
    · exact hx.elim (fun a => .inr (h (go j a))) (fun b => .inl (h b))
  have distinct (x i j) (hi : x ∈ G.active i) (hj : x ∈ A j ∪ B j) :
      G.turn i x ≠ f j x := by
    intro h
    exact hu _ ((leaf j hj).resolve_left fun hx => hu x hx i hi) i (h ▸ G.stays i x hi)
  let H : Graph V (I ⊕ J) := {
    left := G.left
    left_clopen := G.left_clopen
    active := Sum.elim G.active fun j => A j ∪ B j
    clopen := by rintro (i|j); exact G.clopen i; exact (ha j).union (hb j)
    turn := Sum.elim G.turn f
    invol := by rintro (i|j); exact G.invol i; exact exchange_invol (hd j) (e j)
    stays := by
      rintro (i|j) x hx
      · exact G.stays i x hx
      · exact hx.elim (fun a => .inr (go j a)) (fun b => .inl (back j b))
    changes := by
      rintro (i|j) x hx
      · exact G.changes i x hx
      · rcases hx with a | b
        · exact iff_of_false (hr j (go j a)) (not_not.mpr (hl j a))
        · exact iff_of_true (hl j (back j b)) (hr j b)
    unique := by
      rintro x (i|j) (k|l) hi hj h
      · exact congrArg Sum.inl (G.unique x i k hi hj h)
      · exact (distinct x i l hi hj h).elim
      · exact (distinct x k j hj hi h.symm).elim
      · exact congrArg Sum.inr (hone x j l hi hj) }
  have only (j) (x) (hx : x ∈ (A j ∪ B j) ∩ U) (y) :
      H.graph.Adj x y ↔ exchange (e j) x = y := by
    refine ⟨?_, fun h => ⟨.inr j,hx.1,h⟩⟩
    rintro ⟨i|k,hk,h⟩
    · exact (hu x hx.2 i hk).elim
    · exact (hone x k j hk hx.1) ▸ (show exchange (e k) x = y from h)
  refine ⟨H, ⟨?_, rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩,
    fun j x => from_left (e j) x, only⟩
  · apply acyclic_of_leaves G.graph H.graph U hg
    · intro x y h
      change H.graph.Adj x.val y.val at h
      rcases h with ⟨i|j,hi,heq⟩
      · exact ⟨i,hi,heq⟩
      · exact (y.property (heq ▸ (leaf j hi).resolve_left x.property)).elim
    · rintro x hx y z ⟨i|j,hj,h⟩ hz
      · exact (hu x hx i hj).elim
      · exact h.symm.trans ((only j x ⟨hj,hx⟩ z).mp hz)
  · intro j
    ext x
    exact ⟨fun hx => hx.1.resolve_right (fun b => hr j b hx.2), fun a => ⟨.inl a,hl j a⟩⟩
  · intro j
    ext x
    exact ⟨fun hx => hx.1.resolve_left (fun a => hx.2 (hl j a)), fun b => ⟨.inr b,hr j b⟩⟩
  · intro j
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact go j hx
    · exact fun hy => ⟨f j y,back j hy,exchange_invol (hd j) (e j) y⟩
  · intro j D hD _ k
    have eq := swapMap_preserves (vector_value hμ) (ha j) (hb j) (hd j) (e j) (he j) D hD
    rw [show μ k (H.turn (.inr j) '' D) = μ k D from congrFun eq k, sub_self, hw, ite_self]

/-- Restore the original names after installing one group of edges
before the other. Both extensions keep all older turns unchanged. -/
theorem SignedExtension.combine (P : J → Prop)
    {G : Graph V I} {F : Graph V (I ⊕ {j // P j})}
    {L : Graph V ((I ⊕ {j // P j}) ⊕ {j // ¬P j})}
    (μ : K → Set V → ℚ) (A B : J → Set V) (p : J → V) (w : J → K → ℚ)
    (hF : SignedExtension G F μ (fun j => A j.val) (fun j => B j.val)
      (fun j => p j.val) (fun j => w j.val))
    (hL : SignedExtension F L μ (fun j => A j.val) (fun j => B j.val)
      (fun j => p j.val) (fun j => w j.val)) :
    ∃ H : Graph V (I ⊕ J), SignedExtension G H μ A B p w ∧
      ∀ j : {j // P j}, H.turn (.inr j.val) = F.turn (.inr j) := by
  let e := (Equiv.sumCongr (Equiv.refl I) (Equiv.sumCompl P).symm).trans
    (Equiv.sumAssoc _ _ _).symm
  let H : Graph V (I ⊕ J) := {
    left := L.left
    left_clopen := L.left_clopen
    active i := L.active (e i)
    clopen i := L.clopen (e i)
    turn i := L.turn (e i)
    invol i := L.invol (e i)
    stays i := L.stays (e i)
    changes i := L.changes (e i)
    unique x i j hi hj he := e.injective (L.unique x _ _ hi hj he) }
  have first (j : {j // P j}) : e (.inr j.val) = .inl (.inr j) := by
    simp [e, Equiv.sumCompl_symm_apply_of_pos j.property]
  have second (j : {j // ¬P j}) : e (.inr j.val) = .inr j := by
    simp [e, Equiv.sumCompl_symm_apply_of_neg j.property]
  have keep (j : {j // P j}) : H.turn (.inr j.val) = F.turn (.inr j) := by
    change L.turn (e (.inr j.val)) = _
    rw [first, hL.oldTurn]
  have all (j) : H.active (.inr j) ∩ H.left = A j ∧
      H.active (.inr j) ∩ H.leftᶜ = B j ∧ H.turn (.inr j) '' A j = B j ∧
      ∀ D, IsClopen D → D ⊆ A j → ∀ k,
        μ k D - μ k (H.turn (.inr j) '' D) = if p j ∈ D then w j k else 0 := by
    by_cases hj : P j
    · simp only [H, first ⟨j,hj⟩, hL.old, hL.oldTurn, hL.left]
      exact ⟨hF.source ⟨j,hj⟩, hF.target ⟨j,hj⟩, hF.image ⟨j,hj⟩, hF.law ⟨j,hj⟩⟩
    · simp only [H, second ⟨j,hj⟩]
      exact ⟨hL.source ⟨j,hj⟩, hL.target ⟨j,hj⟩, hL.image ⟨j,hj⟩, hL.law ⟨j,hj⟩⟩
  refine ⟨H, ⟨hL.acyclic.anti ?_, hL.left.trans hF.left,
    fun i => (hL.old (.inl i)).trans (hF.old i),
    fun i => (hL.oldTurn (.inl i)).trans (hF.oldTurn i),
    fun j => (all j).1, fun j => (all j).2.1, fun j => (all j).2.2.1,
    fun j => (all j).2.2.2⟩, keep⟩
  rintro x y ⟨i,hi,h⟩
  exact ⟨e i,hi,h⟩

end Paper2.Graph
