import Paper2.CentralPair

/-!
# The fixed central edges of §7.2

One matching identifies the central copies. The other acts by a minimal
return on the first copy before this identification. Their union can be
merged with the earlier forest, whose support is disjoint.
-/

noncomputable section
open TopologicalSpace
namespace Paper2.Graph
open Named Cells Filling

variable {V I J K : Type*} [TopologicalSpace V]

section Merge

variable (G : Graph V I) (H : Graph V J)
    (hd : ∀ i j, Disjoint (G.active i) (H.active j))
    (hl : ∀ j, ∀ x ∈ H.active j, x ∈ G.left ↔ x ∈ H.left)

/-- Keep the first bipartition, requiring agreement only where a new
matching is active. Both sets of names are retained. -/
def merge : Graph V (I ⊕ J) where
  left := G.left
  left_clopen := G.left_clopen
  active := Sum.elim G.active H.active
  clopen := by rintro (i|j); exact G.clopen i; exact H.clopen j
  turn := Sum.elim G.turn H.turn
  invol := by rintro (i|j); exact G.invol i; exact H.invol j
  stays := by rintro (i|j); exact G.stays i; exact H.stays j
  changes := by
    rintro (i|j) x hx
    · exact G.changes i x hx
    · exact (hl j _ (H.stays _ _ hx)).trans
        ((H.changes j x hx).trans (not_congr (hl j x hx)).symm)
  unique := by
    rintro x (i|j) (k|l) hu hv he
    · exact congrArg Sum.inl (G.unique _ _ _ hu hv he)
    · exact (Set.disjoint_left.mp (hd i l) hu hv).elim
    · exact (Set.disjoint_left.mp (hd k j) hv hu).elim
    · exact congrArg Sum.inr (H.unique _ _ _ hu hv he)

@[simp] theorem merge_left : (G.merge H hd hl).left = G.left := rfl
@[simp] theorem merge_active_inl (i : I) :
    (G.merge H hd hl).active (.inl i) = G.active i := rfl
@[simp] theorem merge_active_inr (j : J) :
    (G.merge H hd hl).active (.inr j) = H.active j := rfl
@[simp] theorem merge_turn_inl (i : I) :
    (G.merge H hd hl).turn (.inl i) = G.turn i := rfl
@[simp] theorem merge_turn_inr (j : J) :
    (G.merge H hd hl).turn (.inr j) = H.turn j := rfl

theorem merge_adj {x y : V} :
    (G.merge H hd hl).graph.Adj x y ↔ G.graph.Adj x y ∨ H.graph.Adj x y := by
  constructor
  · rintro ⟨i | j, h⟩
    · exact .inl ⟨i,h⟩
    · exact .inr ⟨j,h⟩
  · rintro (⟨i,h⟩ | ⟨j,h⟩)
    · exact ⟨.inl i,h⟩
    · exact ⟨.inr j,h⟩

theorem merge_graph : (G.merge H hd hl).graph = G.graph ⊔ H.graph := by
  ext x y
  exact G.merge_adj H hd hl

/-- A cycle of the merged graph would stay on a single support. -/
theorem merge_acyclic (hg : G.graph.IsAcyclic) (hh : H.graph.IsAcyclic) :
    (G.merge H hd hl).graph.IsAcyclic := by
  let U := {x | ∃ i, x ∈ G.active i}
  let L := (G.merge H hd hl).graph
  have outside {x : V} (j : J) (hx : x ∈ H.active j) : x ∉ U := by
    rintro ⟨i, hi⟩
    exact Set.disjoint_left.mp (hd i j) hi hx
  have same {x y : V} (hxy : L.Adj x y) : x ∈ U ↔ y ∈ U := by
    rcases (G.merge_adj H hd hl).mp hxy with ⟨i,hi,rfl⟩ | ⟨j,hj,rfl⟩
    · exact iff_of_true ⟨i,hi⟩ ⟨i,G.stays _ _ hi⟩
    · exact iff_of_false (outside j hj) (outside j (H.stays _ _ hj))
  have constant {x y : V} (hxy : L.Reachable x y) : x ∈ U ↔ y ∈ U := by
    rw [SimpleGraph.reachable_iff_reflTransGen] at hxy
    induction hxy with
    | refl => exact Iff.rfl
    | tail _ ha ih => exact ih.trans (same ha)
  change L.IsAcyclic
  intro x p hp
  let C := {y | x ∈ U ↔ y ∈ U}
  have hc : ∀ y ∈ p.support, y ∈ C :=
    fun _ hy => constant (SimpleGraph.Walk.reachable_of_mem_support p.start_mem_support hy)
  have hC : (L.induce C).IsAcyclic := by
    by_cases hx : x ∈ U
    · apply (hg.induce C).anti
      intro y z h
      apply Or.resolve_right ((G.merge_adj H hd hl).mp h)
      rintro ⟨j,hj,_⟩
      exact outside j hj (y.property.mp hx)
    · apply (hh.induce C).anti
      intro y z h
      apply Or.resolve_left ((G.merge_adj H hd hl).mp h)
      rintro ⟨i,hi,_⟩
      exact hx (y.property.mpr ⟨i,hi⟩)
  apply hC (p.induce C hc)
  apply SimpleGraph.Walk.IsCycle.of_map (f := (SimpleGraph.Embedding.induce _).toHom)
  simpa using hp

theorem merge_pairs : (G.merge H hd hl).pairs = G.pairs ∪ H.pairs := by
  ext r
  constructor
  · rintro ⟨i | j, hc, ha, he⟩
    · exact .inl ⟨i,hc,ha,he⟩
    · exact .inr ⟨j,hc,fun x hx => ⟨(ha hx).1, (hl j x (ha hx).1).mp (ha hx).2⟩,he⟩
  · rintro (⟨i,h⟩ | ⟨j,hc,ha,he⟩)
    · exact ⟨.inl i,h⟩
    · exact ⟨.inr j,hc,fun x hx => ⟨(ha hx).1, (hl j x (ha hx).1).mpr (ha hx).2⟩,he⟩

end Merge

variable {X Y : Set V}

private theorem dense_move_ne [T1Space V] (hi : X.Infinite) (L : X ≃ₜ X)
    (hD : ∀ x, Dense {y | Relation.EqvGen (fun a b => L a = b) x y})
    (x : X) : x ≠ L x := by
  intro he
  have eq (a b : X) (h : Relation.EqvGen (fun u v => L u = v) a b) : a = x ↔ b = x := by
    induction h with
    | rel a b h =>
      rw [← h, ← L.injective.eq_iff (a := a) (b := x), ← he]
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ha hb => exact ha.trans hb
  apply hi
  refine (Set.finite_singleton x.val).subset fun y hy => ?_
  exact closure_minimal (s := {u : X | Relation.EqvGen (fun a b => L a = b) x u})
    (t := (Subtype.val : X → V) ⁻¹' {x.val})
    (fun u hu => congrArg Subtype.val ((eq x u hu).mp rfl))
    (isClosed_singleton.preimage continuous_subtypeVal) (hD x ⟨y,hy⟩)

/-- Convert an identification and a dense return to two names. The
return is a two-step path in the resulting graph. -/
theorem central_pair_of_return [T1Space V] {Q : Type*} [AddCommMonoid Q]
    {μ : Set V → Q} (hμ : Avoidance.ClopenValue μ)
    (hx : IsClopen X) (hy : IsClopen Y) (hd : Disjoint X Y) (hi : X.Infinite)
    (e : X ≃ₜ Y) (he : ∀ U, IsClopen U → value μ X U = value μ Y (e '' U))
    (L : X ≃ₜ X) (hL : ∀ U, IsClopen U → value μ X (L '' U) = value μ X U)
    (hD : ∀ x, Dense {y | Relation.EqvGen (fun a b => L a = b) x y}) :
    ∃ G : Graph V Bool, G.left = X ∧ (∀ i, G.active i = X ∪ Y) ∧
      (∀ i, G.turn i '' X = Y) ∧ G.graph.IsAcyclic ∧
      (∀ i U, IsClopen U → μ (G.turn i '' U) = μ U) ∧
      (∀ x ∈ X, X ⊆ closure {v | G.graph.Reachable x v}) ∧
      (∀ x : X, G.turn false x.val = (e x).val) ∧
      (∀ x : X, G.turn true x.val = (e (L x)).val) ∧
      ∀ x : X, G.graph.Reachable x.val (L x).val := by
  let f : Bool → X ≃ₜ Y := fun i => if i then L.trans e else e
  let u (i : Bool) := swapMap hx hy hd (f i)
  have inv (i : Bool) : Function.Involutive (u i) := exchange_invol hd (f i)
  have left (i : Bool) (x : X) : u i x.val = (f i x).val := from_left _ _
  have go (i : Bool) {x : V} (h : x ∈ X) : u i x ∈ Y :=
    (left i ⟨x,h⟩).symm ▸ (f i ⟨x,h⟩).property
  have back (i : Bool) {y : V} (h : y ∈ Y) : u i y ∈ X :=
    show exchange (f i) y ∈ X by
      rw [from_right hd _ ⟨y,h⟩]
      exact ((f i).symm ⟨y,h⟩).property
  have diff {x : V} (h : x ∈ X) : u false x ≠ u true x := by
    rw [left false ⟨x,h⟩, left true ⟨x,h⟩]
    exact fun eq => dense_move_ne hi L hD ⟨x,h⟩ (e.injective (Subtype.ext eq))
  have unique (x : V) (h : x ∈ X ∪ Y) : u false x ≠ u true x := by
    rcases h with h | h
    · exact diff h
    · intro eq
      apply diff (back false h)
      rw [inv, eq, inv]
  let G : Graph V Bool := {
    left := X
    left_clopen := hx
    active := fun _ => X ∪ Y
    clopen := fun _ => hx.union hy
    turn := u
    invol := inv
    stays := fun i _ h => h.elim (fun a => .inr (go i a)) (fun b => .inl (back i b))
    changes := by
      intro i x h
      rcases h with h | h
      · exact iff_of_false (fun a => Set.disjoint_left.mp hd a (go i h)) (not_not.mpr h)
      · exact iff_of_true (back i h) (fun a => Set.disjoint_left.mp hd a h)
    unique := by
      intro x i j hx _ eq
      cases i <;> cases j
      · rfl
      · exact (unique x hx eq).elim
      · exact (unique x hx eq.symm).elim
      · rfl }
  have step (x : X) : G.graph.Reachable x.val (L x).val := by
    have h₁ : G.graph.Adj x.val (e (L x)).val := ⟨true, .inl x.property, left true x⟩
    have h₂ : G.graph.Adj (L x).val (e (L x)).val :=
      ⟨false, .inl (L x).property, left false (L x)⟩
    exact h₁.reachable.trans h₂.reachable.symm
  have path (x y : X) (h : Relation.EqvGen (fun a b => L a = b) x y) :
      G.graph.Reachable x.val y.val := by
    induction h with
    | rel a b h => exact h ▸ step a
    | refl => exact .rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ha hb => exact ha.trans hb
  have returns (x : V) (h : x ∈ X) : X ⊆ closure {v | G.graph.Reachable x v} :=
    fun y hy => map_mem_closure continuous_subtypeVal (hD ⟨x,h⟩ ⟨y,hy⟩)
      (fun b hb => path _ b hb)
  refine ⟨G, rfl, fun _ => rfl, ?_, G.acyclic_of_dense_left hi returns, ?_, returns,
    left false, left true, step⟩
  · intro i
    ext y
    constructor
    · rintro ⟨x,h,rfl⟩
      exact go i h
    · exact fun h => ⟨u i y, back i h, inv i y⟩
  · intro i
    apply swapMap_preserves hμ hx hy hd (f i)
    cases i
    · exact he
    · intro U hu
      have hc : IsClopen (L '' U) := ⟨L.isClosedMap _ hu.1, L.isOpenMap _ hu.2⟩
      change value μ X U = value μ Y ((e ∘ L) '' U)
      rw [Set.image_comp, ← he _ hc, hL _ hu]

section Signed

variable [CompactSpace V] [MetrizableSpace V] [ZeroDimensionalSpace V]
    [PerfectSpace V] {μ : K → Set V → ℚ}

/-- The two fixed matchings and the return witness used in §7.4. -/
theorem signed_central_return (hμ : ∀ k, ClopenCharge (μ k)) (hf : Fills μ)
    (hx : IsClopen X) (hy : IsClopen Y) (hnx : X.Nonempty) (hny : Y.Nonempty)
    (hd : Disjoint X Y) (he : ∀ k, μ k X = μ k Y) :
    ∃ (G : Graph V Bool) (L : X ≃ₜ X), G.left = X ∧ (∀ i, G.active i = X ∪ Y) ∧
      (∀ i, G.turn i '' X = Y) ∧ G.graph.IsAcyclic ∧
      (∀ i U, IsClopen U → ∀ k, μ k (G.turn i '' U) = μ k U) ∧
      (∀ x ∈ X, X ⊆ closure {v | G.graph.Reachable x v}) ∧
      (∀ x : X, G.turn true x.val = G.turn false (L x).val) ∧
      (∀ x : X, G.graph.Reachable x.val (L x).val) ∧
      ∀ x, Dense {y | Relation.EqvGen (fun a b => L a = b) x y} := by
  let := metrizableSpaceMetric V
  have : CompactSpace X := isCompact_iff_compactSpace.mp hx.1.isCompact
  have : Nonempty X := hnx.to_subtype
  have hi : X.Infinite := infinite_of_mem_nhds hnx.choose (hx.2.mem_nhds hnx.choose_spec)
  obtain ⟨e, hp⟩ := homogeneous_filling hμ hf X Y hx hy hnx hny (funext he)
  obtain ⟨L, hL, hD⟩ := Towers.minimal (Towers.reduce_signed
    (fun k => charge_value (hμ k) hx) (fills_value hf hx))
  obtain ⟨G, hleft, hact, him, hg, hv, hr, h₁, h₂, hstep⟩ :=
    central_pair_of_return (vector_value hμ) hx hy hd hi e hp L hL hD
  exact ⟨G, L, hleft, hact, him, hg, fun i U h => congrFun (hv i U h), hr,
    fun x => (h₂ x).trans (h₁ (L x)).symm, hstep, hD⟩

/-- The central pair of §7.2 preserves every signed coordinate. -/
theorem signed_central_pair (hμ : ∀ k, ClopenCharge (μ k)) (hf : Fills μ)
    (hx : IsClopen X) (hy : IsClopen Y) (hnx : X.Nonempty) (hny : Y.Nonempty)
    (hd : Disjoint X Y) (he : ∀ k, μ k X = μ k Y) :
    ∃ G : Graph V Bool, G.left = X ∧ (∀ i, G.active i = X ∪ Y) ∧
      (∀ i, G.turn i '' X = Y) ∧ G.graph.IsAcyclic ∧
      (∀ i U, IsClopen U → ∀ k, μ k (G.turn i '' U) = μ k U) ∧
      ∀ x ∈ X, X ⊆ closure {v | G.graph.Reachable x v} := by
  obtain ⟨G, _, hleft, hact, him, hg, hv, hr, _⟩ :=
    signed_central_return hμ hf hx hy hnx hny hd he
  exact ⟨G, hleft, hact, him, hg, hv, hr⟩

end Signed

end Paper2.Graph
