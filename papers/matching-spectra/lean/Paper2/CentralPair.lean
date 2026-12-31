import Paper2.TowerRealization

/-!
The central two matchings of Theorem 6. The second matching is obtained
by first applying the minimal return on the left. Every two-color cycle
would trap an entire dense return orbit in a finite set.
-/

noncomputable section

namespace Paper2.Graph
open TopologicalSpace Named Cells

variable {V Q : Type*} [TopologicalSpace V] {X Y : Set V}

/-- With only two colors, the two distinct neighbors of a cycle vertex
are all its neighbors. Thus every vertex reachable from it is on the cycle. -/
theorem acyclic_of_dense_left [T1Space V] (G : Graph V Bool) (hi : G.left.Infinite)
    (hr : ∀ x ∈ G.left, G.left ⊆ closure {y | G.graph.Reachable x y}) :
    G.graph.IsAcyclic := by
  intro v c hc
  have closed {x y : V} (hx : x ∈ c.toSubgraph.verts) (hxy : G.graph.Adj x y) :
      y ∈ c.toSubgraph.verts := by
    obtain ⟨a, b, hab, he⟩ := Set.ncard_eq_two.mp
      (hc.ncard_neighborSet_toSubgraph_eq_two (c.mem_verts_toSubgraph.mp hx))
    have ha : c.toSubgraph.Adj x a := show a ∈ c.toSubgraph.neighborSet x by simp [he]
    have hb : c.toSubgraph.Adj x b := show b ∈ c.toSubgraph.neighborSet x by simp [he]
    obtain ⟨i, _, hi⟩ := c.toSubgraph.adj_sub ha
    obtain ⟨j, _, hj⟩ := c.toSubgraph.adj_sub hb
    obtain ⟨k, _, hk⟩ := hxy
    have hij : i ≠ j := by rintro rfl; exact hab (hi.symm.trans hj)
    have h : k = i ∨ k = j := by cases i <;> cases j <;> cases k <;> simp_all only [ne_eq] <;> decide
    rcases h with rfl | rfl
    · rw [← hk, hi]
      exact c.toSubgraph.edge_vert ha.symm
    · rw [← hk, hj]
      exact c.toSubgraph.edge_vert hb.symm
  have trapped {y : V} (hy : G.graph.Reachable v y) : y ∈ c.toSubgraph.verts := by
    rw [SimpleGraph.reachable_iff_reflTransGen] at hy
    induction hy with
    | refl => exact c.start_mem_verts_toSubgraph
    | tail _ hxy ih => exact closed ih hxy
  have hit : ∃ x ∈ G.left, G.graph.Reachable v x := by
    by_cases hv : v ∈ G.left
    · exact ⟨v, hv, .rfl⟩
    have h : G.graph.Adj v c.snd := c.toSubgraph.adj_sub (c.toSubgraph_adj_snd hc.not_nil)
    refine ⟨c.snd, ?_, h.reachable⟩
    obtain ⟨i, hi, he⟩ := h
    exact he ▸ (G.changes i v hi).mpr hv
  obtain ⟨x, hx, hvx⟩ := hit
  have hf : c.toSubgraph.verts.Finite := by
    rw [c.verts_toSubgraph]
    exact List.finite_toSet _
  exact hi (hf.subset ((hr x hx).trans
    (closure_minimal (fun _ h => trapped (hvx.trans h)) hf.isClosed)))

section Preservation

variable [AddCommMonoid Q] {μ : Set V → Q}

omit [AddCommMonoid Q] in
private theorem image_piece (f : V ≃ₜ V) (e : X ≃ₜ Y)
    (hp : ∀ U, IsClopen U → value μ X U = value μ Y (e '' U))
    (hr : ∀ y : Y, f.symm y.val = (e.symm y).val)
    {U : Set V} (hu : IsClopen U) : μ (U ∩ X) = μ (f '' U ∩ Y) := by
  have h := hp _ (hu.preimage continuous_subtypeVal)
  have he : e '' (Subtype.val ⁻¹' U) = Subtype.val ⁻¹' (f '' U) := by
    ext y
    rw [Homeomorph.image_eq_preimage_symm, Homeomorph.image_eq_preimage_symm]
    exact show (e.symm y).val ∈ U ↔ f.symm y.val ∈ U by rw [hr]
  rw [he] at h
  simpa only [value, Set.image_preimage_eq_inter_range, Subtype.range_val] using h

/-- A prescribed homeomorphism of two clopens extends by exchange,
preserving the value of every clopen of the ambient space. -/
theorem Named.swapMap_preserves (h : Avoidance.ClopenValue μ) (hx : IsClopen X)
    (hy : IsClopen Y) (hd : Disjoint X Y) (e : X ≃ₜ Y)
    (hp : ∀ U, IsClopen U → value μ X U = value μ Y (e '' U))
    (U : Set V) (hu : IsClopen U) : μ (swapMap hx hy hd e '' U) = μ U := by
  let f := swapMap hx hy hd e
  have hl : ∀ x : X, f x.val = (e x).val := from_left e
  have hr : ∀ y : Y, f.symm y.val = (e.symm y).val := from_right hd e
  have hp' (W : Set Y) (hw : IsClopen W) :
      value μ Y W = value μ X (e.symm '' W) := by
    have hw' : IsClopen (e.symm '' W) :=
      ⟨e.symm.isClosedMap _ hw.1, e.symm.isOpenMap _ hw.2⟩
    simpa [Set.image_image] using (hp _ hw').symm
  have hpart (W : Set V) (hw : IsClopen W) :
      μ W = μ (W ∩ X) + μ (W ∩ Y) + μ (W \ (X ∪ Y)) := by
    rw [← Pairing.partition h hw (hx.union hy), Set.inter_union_distrib_left]
    rw [h.union _ _ (hw.inter hx) (hw.inter hy)
      (hd.mono Set.inter_subset_right Set.inter_subset_right)]
  have hout : f '' U \ (X ∪ Y) = U \ (X ∪ Y) := by
    rw [Homeomorph.image_eq_preimage_symm]
    ext x
    change (exchange e x ∈ U ∧ x ∉ X ∪ Y) ↔ (x ∈ U ∧ x ∉ X ∪ Y)
    refine and_congr_left fun hx => ?_
    simp [exchange, show x ∉ X from fun h => hx (.inl h), show x ∉ Y from fun h => hx (.inr h)]
  have hf : IsClopen (f '' U) := ⟨f.isClosedMap _ hu.1, f.isOpenMap _ hu.2⟩
  rw [hpart _ hf, hpart _ hu, hout, ← image_piece f e hp hr hu,
    ← image_piece f e.symm hp' hl hu, add_comm (μ (U ∩ Y))]

end Preservation

private theorem no_fixed_dense [T1Space V] (hi : X.Infinite)
    (L : X ≃ₜ X) (hd : ∀ x, Dense {y | Relation.EqvGen (fun a b => L a = b) x y})
    (x : X) : L x ≠ x := by
  intro he
  have fixed (a b : X) (h : Relation.EqvGen (fun u v => L u = v) a b) :
      a = x ↔ b = x := by
    induction h with
    | rel a b h =>
      rw [← h]
      exact ⟨fun ha => ha ▸ he, fun hb => L.injective (hb.trans he.symm)⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ij => exact ih.trans ij
  apply hi
  refine (Set.finite_singleton x.val).subset ?_
  intro a ha
  have hax : (⟨a, ha⟩ : X) ∈ ({x} : Set X) :=
    closure_minimal (fun y hy => (fixed x y hy).mp rfl) isClosed_singleton (hd x ⟨a, ha⟩)
  exact congrArg Subtype.val (show (⟨a, ha⟩ : X) = x from hax)

private def two_matchings (hx : IsClopen X) (hy : IsClopen Y) (hd : Disjoint X Y)
    (f : Bool → X ≃ₜ Y) (hn : ∀ x, f false x ≠ f true x) : Graph V Bool where
  left := X
  left_clopen := hx
  active _ := X ∪ Y
  clopen _ := hx.union hy
  turn i := swapMap hx hy hd (f i)
  invol i := exchange_invol hd (f i)
  stays := by
    intro i x h
    change exchange (f i) x ∈ X ∪ Y
    rcases h with h | h
    · rw [from_left _ ⟨x, h⟩]
      exact .inr (f i ⟨x, h⟩).property
    · rw [from_right hd _ ⟨x, h⟩]
      exact .inl ((f i).symm ⟨x, h⟩).property
  changes := by
    intro i x h
    change exchange (f i) x ∈ X ↔ x ∉ X
    rcases h with h | h
    · rw [from_left _ ⟨x, h⟩]
      exact iff_of_false
        (fun hm => Set.disjoint_left.mp hd hm (f i ⟨x, h⟩).property) (not_not.mpr h)
    · rw [from_right hd _ ⟨x, h⟩]
      exact iff_of_true ((f i).symm ⟨x, h⟩).property (fun hm => Set.disjoint_left.mp hd hm h)
  unique := by
    intro x i j h _ he
    have hn' : exchange (f false) x ≠ exchange (f true) x := by
      rcases h with h | h
      · rw [from_left _ ⟨x, h⟩, from_left _ ⟨x, h⟩]
        exact fun h' => hn _ (Subtype.ext h')
      · let y : Y := ⟨x, h⟩
        rw [from_right hd _ y, from_right hd _ y]
        intro hv
        have h' : (f false).symm y = (f true).symm y := Subtype.ext hv
        apply hn ((f false).symm y)
        rw [(f false).apply_symm_apply, h', (f true).apply_symm_apply]
    cases i <;> cases j
    · rfl
    · exact (hn' he).elim
    · exact (hn' he.symm).elim
    · rfl

/-- The central graph in §10. The first color goes by the chosen
identification of X with Y, the second by that identification after L. -/
theorem central_pair [CompactSpace V] [MetrizableSpace V] [ZeroDimensionalSpace V]
    [PerfectSpace V] [AddCommMonoid Q] {μ : Set V → Q} (h : Pairing.Splitting μ)
    (hs : SimpleCone Q) (hr : Refines Q) (hx : IsClopen X) (hy : IsClopen Y)
    (hnx : X.Nonempty) (hny : Y.Nonempty) (hd : Disjoint X Y) (he : μ X = μ Y) :
    ∃ G : Graph V Bool, G.left = X ∧ (∀ i, G.active i = X ∪ Y) ∧
      (∀ i, G.turn i '' X = Y) ∧ G.graph.IsAcyclic ∧
      (∀ i U, IsClopen U → μ (G.turn i '' U) = μ U) ∧
      ∀ x ∈ X, X ⊆ closure {v | G.graph.Reachable x v} := by
  let := metrizableSpaceMetric V
  have : CompactSpace X := isCompact_iff_compactSpace.mp hx.1.isCompact
  have : Nonempty X := hnx.to_subtype
  have hi : X.Infinite := infinite_of_mem_nhds hnx.choose (hx.2.mem_nhds hnx.choose_spec)
  obtain ⟨e, hp⟩ := homogeneous_splitting h X Y hx hy hnx hny he
  obtain ⟨L, hL, hD⟩ := Towers.lemma7 (splitting_value h hx) hs hr
  let f : Bool → X ≃ₜ Y := fun i => if i then L.trans e else e
  have hn (x : X) : f false x ≠ f true x :=
    fun eq => no_fixed_dense hi L hD x (e.injective eq.symm)
  let G := two_matchings hx hy hd f hn
  have go (i : Bool) (a : X) : G.turn i a.val = (f i a).val := from_left _ _
  have near (a : X) : G.graph.Reachable a.val (L a).val := by
    have h₁ : G.graph.Adj a.val (e (L a)).val := ⟨true, .inl a.property, go true a⟩
    have h₂ : G.graph.Adj (L a).val (e (L a)).val :=
      ⟨false, .inl (L a).property, go false (L a)⟩
    exact h₁.reachable.trans h₂.reachable.symm
  have path (a b : X) (hab : Relation.EqvGen (fun u v => L u = v) a b) :
      G.graph.Reachable a.val b.val := by
    induction hab with
    | rel u v h => exact h ▸ near u
    | refl => exact .rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ij => exact ih.trans ij
  have returns (x : V) (h : x ∈ X) : X ⊆ closure {v | G.graph.Reachable x v} := by
    intro y hy
    exact map_mem_closure continuous_subtypeVal (hD ⟨x, h⟩ ⟨y, hy⟩)
      (fun b hb => path ⟨x, h⟩ b hb)
  refine ⟨G, rfl, fun _ => rfl, ?_, acyclic_of_dense_left G hi returns, ?_, returns⟩
  · intro i
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [go i ⟨x, hx⟩]
      exact (f i ⟨x, hx⟩).property
    · intro hy
      let b : Y := ⟨y, hy⟩
      exact ⟨_, ((f i).symm b).property,
        (go i _).trans (congrArg Subtype.val ((f i).apply_symm_apply b))⟩
  · intro i
    apply swapMap_preserves h.toClopenValue hx hy hd (f i)
    cases i
    · exact hp
    · intro U hu
      have hu' : IsClopen (L '' U) := ⟨L.isClosedMap _ hu.1, L.isOpenMap _ hu.2⟩
      change value μ X U = value μ Y ((e ∘ L) '' U)
      rw [Set.image_comp, ← hp _ hu', hL _ hu]

end Paper2.Graph
