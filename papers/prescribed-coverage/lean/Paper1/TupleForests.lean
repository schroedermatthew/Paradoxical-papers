import Paper1.TupleLimits
import Paper1.Forests

/-!
# Paper 1: tuples that give a forest without parallel edges (Section 9.4)

`isForest_iff` describes these tuples by words of indices without returns. Each word gives an open
condition, so these tuples form a `G_δ`. `IsForest.card_add_components_le` is the count at the end of the section. It
gives Hall's condition if at least two labels are present at every vertex (`IsForest.hall`).
-/

namespace Paper1

open Topology TopologicalSpace

namespace SideData

variable {I X : Type*} [TopologicalSpace X] (S : SideData I X)

/-! ### The graph of a tuple -/

/-- **The graph of a tuple**, with the edges `{x, h i x}`. -/
noncomputable abbrev graph (h : S.Tuples) : SimpleGraph X := labelGraph (S.label h)

/-- The label `i` is present at `x`, as an outgoing or an incoming label. -/
def Present (i : I) (x : X) : Prop := x ∈ S.D i ∨ x ∈ S.R i

variable {S} {h : S.Tuples}

theorem Present.swap {i : I} {x : X} (hx : S.Present i x) : S.Present i (swap (h i) x) :=
  hx.elim (fun hD => Or.inr (swap_mem_right _ hD))
    fun hR => Or.inl (swap_mem_left (S.disjoint_DR i) _ hR)

theorem Present.swap_ne {i : I} {x : X} (hx : S.Present i x) : Paper1.swap (h i) x ≠ x := by
  intro e
  rcases hx with hD | hR
  · have h1 := swap_mem_right (h i) hD
    rw [e] at h1
    exact Set.disjoint_left.1 (S.disjoint_DR i) hD h1
  · have h1 := swap_mem_left (S.disjoint_DR i) (h i) hR
    rw [e] at h1
    exact Set.disjoint_left.1 (S.disjoint_DR i) h1 hR

theorem graph_adj {x y : X} :
    (S.graph h).Adj x y ↔ ∃ i, S.Present i x ∧ swap (h i) x = y := by
  constructor
  · rintro ⟨_, ⟨i, hi, e⟩ | ⟨i, hi, e⟩⟩
    · exact ⟨i, Or.inl hi, e⟩
    · have e' : swap (h i) y = x := e
      refine ⟨i, Or.inr ?_, ?_⟩
      · rw [← e']
        exact swap_mem_right _ hi
      · rw [← e', swap_swap (S.disjoint_DR i)]
  · rintro ⟨i, hx, rfl⟩
    refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨hx.swap_ne.symm, ?_⟩
    rcases hx with hD | hR
    · exact Or.inl ⟨i, hD, rfl⟩
    · exact Or.inr ⟨i, swap_mem_left (S.disjoint_DR i) _ hR, swap_swap (S.disjoint_DR i) _ x⟩

variable (S)

/-- **A forest without parallel edges** (Section 9.4): the graph has no cycle, and different labels never
give the same edge. -/
structure IsForest (h : S.Tuples) : Prop where
  acyclic : (S.graph h).IsAcyclic
  no_parallel : ∀ i j x y, x ∈ S.D i → y ∈ S.D j → s(x, S.label h i x) = s(y, S.label h j y) → i = j

/-- The word `w` of indices leads from `x` to `y`, and at each step the label is present. -/
def Follows (h : S.Tuples) : List I → X → X → Prop
  | [], x, y => x = y
  | i :: w, x, y => S.Present i x ∧ Follows h w (swap (h i) x) y

/-- No point returns to itself along a nonempty word whose consecutive indices are distinct. -/
def NoReturn (h : S.Tuples) : Prop :=
  ∀ w : List I, w ≠ [] → w.IsChain (· ≠ ·) → ∀ x, ¬S.Follows h w x x

variable {S}

/-- Two labels with the same edge at a vertex are equal. -/
theorem IsForest.eq_of_swap_eq (hF : S.IsForest h) {i j : I} {x : X} (hi : S.Present i x)
    (hj : S.Present j x) (e : swap (h i) x = swap (h j) x) : i = j := by
  -- the initial vertex of the edge
  have h1 : ∀ k, S.Present k x → ∃ u ∈ S.D k, s(u, S.label h k u) = s(x, swap (h k) x) := by
    rintro k (hD | hR)
    · exact ⟨x, hD, rfl⟩
    · refine ⟨swap (h k) x, swap_mem_left (S.disjoint_DR k) _ hR, ?_⟩
      change s(swap (h k) x, swap (h k) (swap (h k) x)) = _
      rw [swap_swap (S.disjoint_DR k), Sym2.eq_swap]
  obtain ⟨u, hu, hu'⟩ := h1 i hi
  obtain ⟨v, hv, hv'⟩ := h1 j hj
  exact hF.no_parallel i j u v hu hv (by rw [hu', hv', e])

/-- In a simple forest a word with distinct consecutive indices gives a walk that never reverses an
edge. -/
theorem IsForest.exists_walk (hF : S.IsForest h) : ∀ (w : List I) (x y : X), w.IsChain (· ≠ ·) →
    S.Follows h w x y → ∃ p : (S.graph h).Walk x y, p.length = w.length ∧
      p.edges.IsChain (· ≠ ·) ∧ ∀ e ∈ p.edges.head?, ∃ j ∈ w.head?, S.Present j x ∧
        e = s(x, swap (h j) x)
  | [], x, _, _, rfl => ⟨.nil, rfl, by simp, by simp⟩
  | i :: w, x, y, hw, ⟨hx, hf⟩ => by
    obtain ⟨h1, h2⟩ := List.isChain_cons.1 hw
    obtain ⟨p, hp, hc, hhead⟩ := hF.exists_walk w (swap (h i) x) y h2 hf
    refine ⟨.cons (graph_adj.2 ⟨i, hx, rfl⟩) p, by simp [hp], ?_, ?_⟩
    · rw [SimpleGraph.Walk.edges_cons, List.isChain_cons]
      refine ⟨fun e he e' => ?_, hc⟩
      obtain ⟨j, hj, hjp, he'⟩ := hhead e he
      rw [he'] at e'
      have h3 : x = swap (h j) (swap (h i) x) := by
        rcases Sym2.eq_iff.1 e' with ⟨h4, _⟩ | ⟨h4, _⟩
        · exact absurd h4.symm hx.swap_ne
        · exact h4
      refine h1 j hj (hF.eq_of_swap_eq (x := swap (h i) x) hx.swap hjp ?_)
      rw [swap_swap (S.disjoint_DR i), ← h3]
    · intro e he
      rw [SimpleGraph.Walk.edges_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at he
      exact ⟨i, by simp, hx, he.symm⟩

/-- **A walk that never reverses an edge is given by a word** with distinct consecutive indices. -/
theorem exists_word (h : S.Tuples) : ∀ {x y : X} (p : (S.graph h).Walk x y),
    p.edges.IsChain (· ≠ ·) → ∃ w : List I, w.length = p.length ∧ w.IsChain (· ≠ ·) ∧
      S.Follows h w x y ∧ ∀ j ∈ w.head?, ∃ e ∈ p.edges.head?, e = s(x, swap (h j) x)
  | _, _, .nil, _ => ⟨[], rfl, List.isChain_nil, rfl, by simp⟩
  | x, y, .cons hadj p, hc => by
    rw [SimpleGraph.Walk.edges_cons, List.isChain_cons] at hc
    obtain ⟨w, hw, hwc, hf, hhead⟩ := exists_word h p hc.2
    obtain ⟨i, hi, rfl⟩ := graph_adj.1 hadj
    refine ⟨i :: w, by simp [hw], List.isChain_cons.2 ⟨fun j hj => ?_, hwc⟩, ⟨hi, hf⟩, ?_⟩
    · rintro rfl
      obtain ⟨e, he, e'⟩ := hhead i hj
      refine hc.1 e he ?_
      rw [e', swap_swap (S.disjoint_DR i), Sym2.eq_swap]
    · intro j hj
      rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hj
      subst hj
      exact ⟨_, by simp, rfl⟩

/-- **The words describe the forests** (proof of Proposition 9.4). A tuple gives a forest without parallel
edges exactly when no point returns to itself along a nonempty word whose consecutive indices are
distinct. -/
theorem isForest_iff : S.IsForest h ↔ S.NoReturn h := by
  constructor
  · intro hF w hw hc x hf
    obtain ⟨p, hp, hpc, _⟩ := hF.exists_walk w x x hc hf
    have h1 : p.Nil := SimpleGraph.Walk.isPath_iff_nil.1 ((hF.acyclic.isPath_iff_isChain p).2 hpc)
    exact hw (List.length_eq_zero_iff.1 (hp.symm.trans (SimpleGraph.Walk.length_eq_zero_iff.2 h1)))
  · intro hN
    constructor
    · intro v c hc
      obtain ⟨w, hw, hwc, hf, _⟩ := exists_word h c (List.Pairwise.isChain hc.isTrail.edges_nodup)
      refine hN w ?_ hwc v hf
      rintro rfl
      exact hc.not_nil (SimpleGraph.Walk.length_eq_zero_iff.1 hw.symm)
    · intro i j x y hx hy e
      by_contra hij
      have hchain : [i, j].IsChain (· ≠ ·) := by simpa using hij
      rcases Sym2.eq_iff.1 e with ⟨rfl, e1⟩ | ⟨e1, e2⟩
      · have e1' : swap (h i) x = swap (h j) x := e1
        refine hN [i, j] (by simp) hchain x ⟨Or.inl hx, ?_, ?_⟩
        · rw [e1']
          exact Present.swap (Or.inl hy)
        · change swap (h j) (swap (h i) x) = x
          rw [e1', swap_swap (S.disjoint_DR j)]
      · have e1' : x = swap (h j) y := e1
        have e2' : swap (h i) x = y := e2
        refine hN [i, j] (by simp) hchain x ⟨Or.inl hx, ?_, ?_⟩
        · rw [e2']
          exact Or.inl hy
        · change swap (h j) (swap (h i) x) = x
          rw [e2', ← e1']

/-! ### The forests form a `G_δ` -/

variable (S)

/-- The involutions depend continuously on the tuple and the point together. -/
theorem continuous_swap_eval [CompactSpace X] [T2Space X] [MetrizableSpace X] [ZeroDimensionalSpace X] (i : I) :
    Continuous fun p : S.Tuples × X => swap (p.1 i) p.2 := by
  have h1 : Continuous fun p : S.Tuples × X => ((S.action p.1).map (Flips.of i), p.2) :=
    ((Act.continuous_map _).comp (S.isInducing_action.continuous.comp continuous_fst)).prodMk
      continuous_snd
  have h2 : Continuous fun p : S.Tuples × X => (S.action p.1).map (Flips.of i) p.2 :=
    (continuous_eval (F := C(X, X))).comp h1
  simpa only [S.action_of] using h2

/-- To follow a word is a closed condition on the tuple and the two ends. -/
theorem isClosed_follows [CompactSpace X] [T2Space X] [MetrizableSpace X] [ZeroDimensionalSpace X] :
    ∀ w : List I, IsClosed {p : S.Tuples × X × X | S.Follows p.1 w p.2.1 p.2.2}
  | [] => isClosed_eq (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
  | i :: w => by
    have h1 : IsClosed {x | S.Present i x} := (S.isClopen_D i).1.union (S.isClopen_R i).1
    have h2 : Continuous fun p : S.Tuples × X × X => (p.1, swap (p.1 i) p.2.1, p.2.2) :=
      continuous_fst.prodMk (((S.continuous_swap_eval i).comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd))
    exact (h1.preimage (continuous_fst.comp continuous_snd)).inter
      ((isClosed_follows w).preimage h2)

/-- **Avoiding returns along one word is an open condition**, because the space `X` is compact. -/
theorem isOpen_avoid [CompactSpace X] [T2Space X] [MetrizableSpace X] [ZeroDimensionalSpace X] (w : List I) :
    IsOpen {h : S.Tuples | ∀ x, ¬S.Follows h w x x} := by
  have h1 : IsClosed {p : S.Tuples × X | S.Follows p.1 w p.2 p.2} :=
    (S.isClosed_follows w).preimage (continuous_fst.prodMk (continuous_snd.prodMk continuous_snd))
  have h2 := isClosedMap_fst_of_compactSpace _ h1
  have e : {h : S.Tuples | ∀ x, ¬S.Follows h w x x} =
      (Prod.fst '' {p : S.Tuples × X | S.Follows p.1 w p.2 p.2})ᶜ := by
    ext h
    simp
  rw [e]
  exact h2.isOpen_compl

/-- **The tuples that give a forest without parallel edges form a `G_δ`.** -/
theorem isGδ_isForest [Countable I] [CompactSpace X] [T2Space X] [MetrizableSpace X] [ZeroDimensionalSpace X] :
    IsGδ {h : S.Tuples | S.IsForest h} := by
  have e : {h : S.Tuples | S.IsForest h} =
      ⋂ w : {w : List I // w ≠ [] ∧ w.IsChain (· ≠ ·)}, {h | ∀ x, ¬S.Follows h w x x} := by
    ext h
    rw [Set.mem_setOf_eq, isForest_iff, Set.mem_iInter]
    exact ⟨fun hN w => hN w w.2.1 w.2.2, fun hN w h1 h2 => hN ⟨w, h1, h2⟩⟩
  rw [e]
  exact IsGδ.iInter_of_isOpen fun w => S.isOpen_avoid w

/-- An extension of a forest is a forest, because returns project to returns. -/
theorem closedUnderExtensions_isForest : S.ClosedUnderExtensions {h | S.IsForest h} := by
  intro h hF h' q hq
  have h1 : ∀ (w : List I) x y, S.Follows h' w x y → S.Follows h w (q x) (q y) := by
    intro w
    induction w with
    | nil => exact fun x y e => congrArg q e
    | cons i w ih =>
      rintro x y ⟨hx, hf⟩
      refine ⟨hx.imp (hq.mem_D i x).2 (hq.mem_R i x).2, ?_⟩
      rw [← hq.map_swap]
      exact ih _ _ hf
  exact isForest_iff.2 fun w hw hc x hf => isForest_iff.1 hF w hw hc (q x) (h1 w x x hf)

/-! ### Hall's condition in a forest -/

variable {S}

/-- **The count at the end of Section 9.4.** Let `F` be a finite set of vertices, no two of them adjacent, and let at
least two labels be present at each of them. The graph on `F` and its neighbors has at least `2|F|` edges. It is a
finite forest, so the number of its vertices minus the number `b` of its components is the number of its edges.
Therefore `|N(F)| ≥ |F| + b`. -/
theorem IsForest.card_add_components_le [Finite I] (hF : S.IsForest h) {F : Finset X}
    (hC : ∀ x ∈ F, ∀ y ∈ F, ¬(S.graph h).Adj x y) (hdeg : ∀ x ∈ F, 2 ≤ {i | S.Present i x}.ncard) :
    2 * F.card ≤
        ((S.graph h).induce ((F : Set X) ∪ {y | ∃ x ∈ F, (S.graph h).Adj x y})).edgeSet.ncard ∧
      F.card + Nat.card
          ((S.graph h).induce ((F : Set X) ∪ {y | ∃ x ∈ F, (S.graph h).Adj x y})).ConnectedComponent ≤
        {y | ∃ x ∈ F, (S.graph h).Adj x y}.ncard := by
  classical
  obtain ⟨N, hNdef⟩ : ∃ N : Set X, N = {y | ∃ x ∈ F, (S.graph h).Adj x y} := ⟨_, rfl⟩
  rw [← hNdef]
  have hN : N.Finite := by
    have e : N = ⋃ x ∈ F, {y | (S.graph h).Adj x y} := by
      rw [hNdef]
      ext y
      simp
    rw [e]
    exact F.finite_toSet.biUnion fun x _ => labelGraph_finite _ x
  haveI : Finite ((F : Set X) ∪ N : Set X) := (F.finite_toSet.union hN).to_subtype
  -- the number of vertices
  have h1 : Nat.card ((F : Set X) ∪ N : Set X) = F.card + N.ncard := by
    rw [Nat.card_coe_set_eq, Set.ncard_union_eq ?_ F.finite_toSet hN, Set.ncard_coe_finset]
    refine Set.disjoint_left.2 fun y hy hy' => ?_
    rw [hNdef] at hy'
    obtain ⟨x, hx, hxy⟩ := hy'
    exact hC x hx y (Finset.mem_coe.1 hy) hxy
  -- the number of edges
  have h3 : 2 * F.card ≤ ((S.graph h).induce ((F : Set X) ∪ N)).edgeSet.ncard := by
    let L : X → Finset I := fun x => (Set.toFinite {i | S.Present i x}).toFinset
    have hL : ∀ x i, i ∈ L x ↔ S.Present i x := fun x i => Set.Finite.mem_toFinset _
    let E : Finset (Σ _ : X, I) := F.sigma L
    have h4 : 2 * F.card ≤ E.card := by
      rw [Finset.card_sigma, mul_comm, ← smul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun x hx => ?_
      rw [← Set.ncard_eq_toFinset_card]
      exact hdeg x hx
    let φ : (Σ _ : X, I) → Sym2 X := fun q => s(q.1, swap (h q.2) q.1)
    have hφ : Set.InjOn φ (E : Set (Σ _ : X, I)) := by
      rintro ⟨x, i⟩ hx ⟨y, j⟩ hy e
      obtain ⟨hxF, hi⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hx)
      obtain ⟨hyF, hj⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hy)
      have hi' := (hL x i).1 hi
      have hj' := (hL y j).1 hj
      rcases Sym2.eq_iff.1 e with ⟨rfl, e1⟩ | ⟨e1, _⟩
      · rw [hF.eq_of_swap_eq hi' hj' e1]
      · exact absurd (graph_adj.2 ⟨j, hj', e1.symm⟩) (hC y hyF x hxF)
    have hsub : φ '' (E : Set (Σ _ : X, I)) ⊆
        Sym2.map Subtype.val '' ((S.graph h).induce ((F : Set X) ∪ N)).edgeSet := by
      rintro _ ⟨⟨x, i⟩, hx, rfl⟩
      obtain ⟨hxF, hi⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hx)
      have hadj : (S.graph h).Adj x (swap (h i) x) := graph_adj.2 ⟨i, (hL x i).1 hi, rfl⟩
      have hxN : swap (h i) x ∈ N := by
        rw [hNdef]
        exact ⟨x, hxF, hadj⟩
      exact ⟨s(⟨x, Or.inl (Finset.mem_coe.2 hxF)⟩, ⟨swap (h i) x, Or.inr hxN⟩), hadj, rfl⟩
    calc 2 * F.card ≤ E.card := h4
      _ = (φ '' (E : Set (Σ _ : X, I))).ncard := by
        rw [hφ.ncard_image, Set.ncard_coe_finset]
      _ ≤ (Sym2.map Subtype.val '' ((S.graph h).induce ((F : Set X) ∪ N)).edgeSet).ncard :=
        Set.ncard_le_ncard hsub ((Set.toFinite _).image _)
      _ = ((S.graph h).induce ((F : Set X) ∪ N)).edgeSet.ncard :=
        Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  refine ⟨h3, ?_⟩
  have h2 := (hF.acyclic.induce ((F : Set X) ∪ N)).ncard_edgeSet_add_card_connectedComponent
  rw [h1] at h2
  omega

/-- **Hall's condition in a forest** (end of Section 9.4). No two vertices of `C` are adjacent, and at
least two labels are present at each vertex of `C`. Then every finite subset `F` of `C` has at least `|F|`
neighbors, since `|N(F)| ≥ |F| + b ≥ |F|`. -/
theorem IsForest.hall [Finite I] (hF : S.IsForest h) {C : Set X}
    (hC : ∀ x y, (S.graph h).Adj x y → x ∈ C → y ∉ C)
    (hdeg : ∀ x ∈ C, 2 ≤ {i | S.Present i x}.ncard) : Hall (S.graph h) C := fun _ hFC =>
  (Nat.le_add_right _ _).trans (hF.card_add_components_le
    (fun x hx y hy hxy => hC x y hxy (hFC x hx) (hFC y hy)) fun x hx => hdeg x (hFC x hx)).2

/-- **The same count for a constant number of labels.** Let `F` be a finite set on one side with exactly `d ≥ 1`
labels at each of its vertices. The graph on `F` and its neighbors has `d|F|` edges, and
`|N(F)| = (d - 1)|F| + b`, where `b` is the number of its components. -/
theorem IsForest.ncard_neighbors (hF : S.IsForest h) {C : Set X}
    (hC : ∀ x y, (S.graph h).Adj x y → (x ∈ C ↔ y ∉ C)) {F : Finset X} (hFC : ∀ x ∈ F, x ∈ C) {d : ℕ}
    (hd : 1 ≤ d) (hdeg : ∀ x ∈ F, {i | S.Present i x}.ncard = d) :
    ((S.graph h).induce ((F : Set X) ∪ {y | ∃ x ∈ F, (S.graph h).Adj x y})).edgeSet.ncard =
        d * F.card ∧
      {y | ∃ x ∈ F, (S.graph h).Adj x y}.ncard = (d - 1) * F.card + Nat.card
        ((S.graph h).induce
          ((F : Set X) ∪ {y | ∃ x ∈ F, (S.graph h).Adj x y})).ConnectedComponent := by
  refine ncard_neighbors_of_isAcyclic hF.acyclic hC hFC hd fun x hx => ?_
  -- different labels at `x` lead to different neighbors
  have e : {y | (S.graph h).Adj x y} = (fun i => swap (h i) x) '' {i | S.Present i x} := by
    ext y
    constructor
    · intro hxy
      obtain ⟨i, hi, hy⟩ := graph_adj.1 hxy
      exact ⟨i, hi, hy⟩
    · rintro ⟨i, hi, hy⟩
      exact graph_adj.2 ⟨i, hi, hy⟩
  rw [e, Set.InjOn.ncard_image fun i hi j hj hij => hF.eq_of_swap_eq hi hj hij]
  exact hdeg x hx

end SideData

end Paper1
