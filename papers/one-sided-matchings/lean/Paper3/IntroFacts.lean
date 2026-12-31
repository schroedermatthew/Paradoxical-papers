import Paper3.Basic

/-!
# Paper 3, §1.3: Forest expansion and Marks's obstruction to one-sided coverage

The lifted neighbor set consists of all copies of each neighbor of the projection.
- `forest_expansion`: every nonempty finite set `F` in one side of a `d`-regular forest satisfies
  `(d - 1) * F.card + 1 ≤ (G.finNeighbors F).card`, by counting edges and vertices of the
  incident finite forest.
- `marks_obstruction`: if the two edge-star equivalence relations (class size `d`) admit no
  disjoint Borel complete sections, then no Borel matching covers either side on `k` copies
  whenever `¬ d ∣ k`.
- `grid_translation`: on a grid the translation by the first generator pairs side 0 with side 1. In a
  graph of §1.1 it is a clopen perfect matching (`ColorGraph.grid_clopenPerfect`).
-/

noncomputable section
open Classical

namespace Paper3

namespace ColorGraph

variable {V I : Type*} [TopologicalSpace V] [Fintype I] (G : ColorGraph V I)

/-- The finite set of neighbors of a finite set `F` in `G`. -/
def finNeighbors (F : Finset V) : Finset V :=
  F.biUnion fun x => (Finset.univ.filter fun i : I => x ∈ G.active i).image fun i => G.turn i x

/-- §1.3. Every copy of each neighbor of the projection is a neighbor in the copied graph. -/
theorem neighbors_copies {k : ℕ} (S : Finset (Fin k × V)) :
    {y : Fin k × V | ∃ x ∈ S, G.adj x.2 y.2} =
      ↑((Finset.univ : Finset (Fin k)) ×ˢ G.finNeighbors (S.image Prod.snd)) := by
  ext y
  simp only [Set.mem_ofPred_eq, ColorGraph.adj, ColorGraph.finNeighbors, Finset.mem_coe,
    Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_filter]
  constructor
  · rintro ⟨x, hx, i, hi, hiy⟩
    exact ⟨x.2, ⟨x, hx, rfl⟩, i, hi, hiy⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, i, hi, hiy⟩
    exact ⟨x, hx, i, hi, hiy⟩

/-- §1.3. The exact neighbor count on copies, also valid for the empty set or zero copies. -/
theorem card_neighbors_copies {k : ℕ} (S : Finset (Fin k × V)) :
    {y : Fin k × V | ∃ x ∈ S, G.adj x.2 y.2}.ncard =
      k * (G.finNeighbors (S.image Prod.snd)).card := by
  rw [G.neighbors_copies S]
  simp

/-- **§1.3 (expansion of a `d`-regular forest)**: Every nonempty finite set `F` in one side of a
`d`-regular forest has at least `(d - 1) * |F| + 1` neighbors. -/
theorem forest_expansion {d : ℕ} (hF : G.IsForest) (hreg : G.Regular d) (hd : 1 ≤ d)
    {s : Bool} {F : Finset V} (hne : F.Nonempty) (hside : ∀ x ∈ F, G.side x = s) :
    (d - 1) * F.card + 1 ≤ (G.finNeighbors F).card := by
  let N := G.finNeighbors F
  have hN_side : ∀ y ∈ N, G.side y = !s := by
    intro y hy
    simp only [N, finNeighbors, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hy
    obtain ⟨x, hxF, i, hact, rfl⟩ := hy
    rw [G.changes i x hact, hside x hxF]
  have hdisj : Disjoint F N := Finset.disjoint_left.mpr fun x hxF hxN => by
    have h1 := hside x hxF
    have h2 := hN_side x hxN
    rw [h1] at h2; cases s <;> cases h2
  let S : Finset V := F ∪ N
  let H : SimpleGraph S := G.toSimpleGraph.induce (S : Set V)
  have hH_acyc : H.IsAcyclic := fun v p hp => by
    let emb := SimpleGraph.Embedding.induce (G := G.toSimpleGraph) (S : Set V)
    exact hF (p.map emb.toHom) (hp.map emb.injective)
  have hSne : Nonempty S := let ⟨x, hx⟩ := hne; ⟨⟨x, Finset.mem_union_left N hx⟩⟩
  have hbound : H.edgeSet.ncard + 1 ≤ Nat.card S := hH_acyc.ncard_edgeSet_add_one_le_card
  -- Inject the `d * F.card` pairs `⟨x, i⟩` with `x ∈ F` and `x ∈ G.active i` into `H.edgeSet`.
  let Inc : Finset (Σ _ : V, I) := F.sigma fun x => Finset.univ.filter fun i : I => x ∈ G.active i
  have hInc_card : Inc.card = d * F.card := by
    rw [Finset.card_sigma, Finset.sum_congr rfl fun x _ => hreg x, Finset.sum_const, smul_eq_mul,
      mul_comm]
  let mkEdge (p : {q : Σ _ : V, I // q ∈ Inc}) : Sym2 S :=
    have hxF : p.1.1 ∈ F := (Finset.mem_sigma.mp p.2).1
    have hact : p.1.1 ∈ G.active p.1.2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp p.2).2).2
    have hyN : G.turn p.1.2 p.1.1 ∈ N := by
      simp only [N, finNeighbors, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨p.1.1, hxF, p.1.2, hact, rfl⟩
    s(⟨p.1.1, Finset.mem_union_left N hxF⟩, ⟨G.turn p.1.2 p.1.1, Finset.mem_union_right F hyN⟩)
  have hmkEdge_mem : ∀ p, mkEdge p ∈ H.edgeSet := fun p => by
    have hact : p.1.1 ∈ G.active p.1.2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp p.2).2).2
    exact ⟨p.1.2, hact, rfl⟩
  have hmkEdge_inj : Function.Injective mkEdge := by
    intro ⟨⟨x₁, i₁⟩, h1⟩ ⟨⟨x₂, i₂⟩, h2⟩ heq
    have hx₁F : x₁ ∈ F := (Finset.mem_sigma.mp h1).1
    have hx₂F : x₂ ∈ F := (Finset.mem_sigma.mp h2).1
    have hact₁ : x₁ ∈ G.active i₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp h1).2).2
    have hact₂ : x₂ ∈ G.active i₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp h2).2).2
    simp only [mkEdge, Sym2.eq_iff, Subtype.mk.injEq] at heq
    rcases heq with ⟨hx, hturn⟩ | ⟨hx₁_eq, _⟩
    · subst hx
      have hi : i₁ = i₂ := G.unique x₁ i₁ i₂ hact₁ hact₂ hturn
      subst hi; rfl
    · exfalso
      have hs1 := hside x₁ hx₁F
      have hs2 : G.side x₁ = !s := by rw [hx₁_eq, G.changes i₂ x₂ hact₂, hside x₂ hx₂F]
      rw [hs1] at hs2; cases s <;> cases hs2
  have hle_edges : d * F.card ≤ H.edgeSet.ncard := by
    have hsub : Set.range mkEdge ⊆ H.edgeSet := by
      rintro _ ⟨p, rfl⟩; exact hmkEdge_mem p
    have h1 : (Set.range mkEdge).ncard ≤ H.edgeSet.ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite H.edgeSet)
    have h2 : (Set.range mkEdge).ncard = Fintype.card {q : Σ _ : V, I // q ∈ Inc} := by
      rw [Set.ncard_range_of_injective hmkEdge_inj, Nat.card_eq_fintype_card]
    rw [h2, Fintype.card_coe, hInc_card] at h1
    exact h1
  have hcardS : Nat.card S = F.card + N.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_union_of_disjoint hdisj]
  have hcalc : d * F.card = (d - 1) * F.card + F.card := by
    cases d with
    | zero => omega
    | succ d' => simp [Nat.succ_mul]
  have hN : N.card = (G.finNeighbors F).card := rfl
  omega

/-- **§1.3 (`k`-copy expansion remark)**: On `k ≥ 1` copies of a `d`-regular forest, any nonempty
finite set `S ⊆ Fin k × V` contained in one side, projecting to `F = S.image Prod.snd`, has
`S.card ≤ k * F.card` and `k * (G.finNeighbors F).card ≥ (d - 1) * S.card + k`
(giving expansion ratio `d - 1 = 1 + (d - 2)` as in [MU16, Theorem 1.3]). -/
theorem forest_expansion_copies {d k : ℕ} (hF : G.IsForest) (hreg : G.Regular d)
    (hd : 1 ≤ d) (_hk : 1 ≤ k) {s : Bool} {S : Finset (Fin k × V)}
    (hne : S.Nonempty) (hside : ∀ p ∈ S, G.side p.2 = s) :
    let F := S.image Prod.snd
    S.card ≤ k * F.card ∧ (d - 1) * S.card + k ≤ k * (G.finNeighbors F).card := by
  intro F
  have hFne : F.Nonempty := hne.image Prod.snd
  have hFside : ∀ x ∈ F, G.side x = s := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    exact hside p hp
  have hsub : S ⊆ (Finset.univ : Finset (Fin k)) ×ˢ F := fun p hp =>
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hp⟩
  have hScard : S.card ≤ k * F.card := by
    have h1 := Finset.card_le_card hsub
    simpa [Finset.card_product] using h1
  have hexp := G.forest_expansion hF hreg hd hFne hFside
  refine ⟨hScard, ?_⟩
  calc (d - 1) * S.card + k
      ≤ (d - 1) * (k * F.card) + k := Nat.add_le_add_right (Nat.mul_le_mul_left _ hScard) k
    _ = k * ((d - 1) * F.card + 1) := by ring
    _ ≤ k * (G.finNeighbors F).card := Nat.mul_le_mul_left k hexp

/-- §1.3. Expansion stated directly for the neighbor set in the graph of copies. -/
theorem forest_expansion_lifted {d k : ℕ} (hF : G.IsForest) (hreg : G.Regular d)
    (hd : 1 ≤ d) (hk : 1 ≤ k) {s : Bool} {S : Finset (Fin k × V)}
    (hne : S.Nonempty) (hside : ∀ p ∈ S, G.side p.2 = s) :
    (d - 1) * S.card + k ≤ {y : Fin k × V | ∃ x ∈ S, G.adj x.2 y.2}.ncard := by
  rw [G.card_neighbors_copies S]
  exact (G.forest_expansion_copies hF hreg hd hk hne hside).2

end ColorGraph

/-- **§1.3 (Marks [Mar16] one-sided obstruction)**: If two equivalence relations on an edge space
`E` with classes `C₀ e` and `C₁ e` of size `d` admit no disjoint Borel complete sections, then
for any copy count `k` indivisible by `d` there is no Borel integer load with sum `k` on every
`C₀`-class and sum at most `k` on every `C₁`-class. -/
theorem marks_obstruction {E : Type*} [MeasurableSpace E]
    (d k : ℕ) (hndvd : ¬ d ∣ k)
    (C₀ C₁ : E → Finset E)
    (hcard₀ : ∀ e, (C₀ e).card = d) (hcard₁ : ∀ e, (C₁ e).card = d)
    (hno : ∀ A₀ A₁ : Set E, MeasurableSet A₀ → MeasurableSet A₁ → Disjoint A₀ A₁ →
      (∀ e, ∃ e' ∈ C₀ e, e' ∈ A₀) → (∀ e, ∃ e' ∈ C₁ e, e' ∈ A₁) → False)
    (ℓ : E → ℕ) (hm : Measurable ℓ)
    (hsrc : ∀ e, ∑ e' ∈ C₀ e, ℓ e' = k) (htar : ∀ e, ∑ e' ∈ C₁ e, ℓ e' ≤ k) : False := by
  let A₀ : Set E := ℓ ⁻¹' {n | k < d * n}
  let A₁ : Set E := ℓ ⁻¹' {n | d * n < k}
  have hA₀ : MeasurableSet A₀ := hm (DiscreteMeasurableSpace.forall_measurableSet _)
  have hA₁ : MeasurableSet A₁ := hm (DiscreteMeasurableSpace.forall_measurableSet _)
  have hdisj : Disjoint A₀ A₁ := Set.disjoint_left.mpr fun e h0 h1 => by
    change k < d * ℓ e at h0; change d * ℓ e < k at h1; omega
  have hsec₀ : ∀ e, ∃ e' ∈ C₀ e, e' ∈ A₀ := fun e => by
    by_contra hall
    push Not at hall
    have hlt : ∀ e' ∈ C₀ e, d * ℓ e' < k := fun e' he' => by
      have hle : d * ℓ e' ≤ k := not_lt.mp (hall e' he')
      have hne : d * ℓ e' ≠ k := fun heq => hndvd ⟨ℓ e', heq.symm⟩
      omega
    have hdpos : 0 < d := Nat.pos_of_ne_zero fun h0 => by
      subst h0
      have hce : C₀ e = ∅ := Finset.card_eq_zero.mp (hcard₀ e)
      have hk0 := hsrc e
      rw [hce, Finset.sum_empty] at hk0
      exact hndvd (hk0 ▸ dvd_zero 0)
    have hne : (C₀ e).Nonempty := Finset.card_pos.mp (by rw [hcard₀ e]; exact hdpos)
    have hsum_lt : ∑ e' ∈ C₀ e, d * ℓ e' < ∑ _e' ∈ C₀ e, k :=
      Finset.sum_lt_sum_of_nonempty hne hlt
    rw [← Finset.mul_sum, hsrc e, Finset.sum_const, hcard₀ e, smul_eq_mul] at hsum_lt
    omega
  have hsec₁ : ∀ e, ∃ e' ∈ C₁ e, e' ∈ A₁ := fun e => by
    by_contra hall
    push Not at hall
    have hgt : ∀ e' ∈ C₁ e, k < d * ℓ e' := fun e' he' => by
      have hge : k ≤ d * ℓ e' := not_lt.mp (hall e' he')
      have hne : d * ℓ e' ≠ k := fun heq => hndvd ⟨ℓ e', heq.symm⟩
      omega
    have hdpos : 0 < d := Nat.pos_of_ne_zero fun h0 => by
      subst h0
      have hce : C₀ e = ∅ := Finset.card_eq_zero.mp (hcard₀ e)
      have hk0 := hsrc e
      rw [hce, Finset.sum_empty] at hk0
      exact hndvd (hk0 ▸ dvd_zero 0)
    have hne : (C₁ e).Nonempty := Finset.card_pos.mp (by rw [hcard₁ e]; exact hdpos)
    have hsum_lt : ∑ _e' ∈ C₁ e, k < ∑ e' ∈ C₁ e, d * ℓ e' :=
      Finset.sum_lt_sum_of_nonempty hne hgt
    rw [← Finset.mul_sum, Finset.sum_const, hcard₁ e, smul_eq_mul] at hsum_lt
    have hmul : d * ∑ e' ∈ C₁ e, ℓ e' ≤ d * k := Nat.mul_le_mul_left d (htar e)
    omega
  exact hno A₀ A₁ hA₀ hA₁ hdisj hsec₀ hsec₁

/-- **§1.3 (grids)**: On a grid adjacent vertices lie on opposite sides. So the translation `T` by
the first generator pairs every vertex on side 0 with a distinct vertex on side 1, and its inverse
accounts for all of side 1. -/
theorem grid_translation {V : Type*} [TopologicalSpace V] (side : V → Bool) (T : V ≃ₜ V)
    (h : ∀ x, side (T x) = !side x) :
    ∃ f : {x // side x = false} ≃ₜ {x // side x = true},
      (∀ x, (f x).val = T x.val) ∧ ∀ y, (f.symm y).val = T.symm y.val := by
  refine ⟨T.subtype fun x => ?_, fun _ => rfl, fun _ => rfl⟩
  rw [h]
  cases side x <;> simp

/-- **§1.3 (grids with clopen sides)**: In a graph of §1.1 let one color join every vertex `x` on
side 0 to `T x`. Then this color occurs at every vertex, so it is a clopen perfect matching on one
copy. -/
theorem ColorGraph.grid_clopenPerfect {V I : Type*} [TopologicalSpace V] (G : ColorGraph V I)
    (T : V ≃ₜ V) (hT : ∀ x, G.side (T x) = !G.side x) (i : I)
    (hi : ∀ x, G.side x = false → x ∈ G.active i ∧ G.turn i x = T x) :
    1 ∈ G.clopenPerfect := by
  have hall : ∀ x, x ∈ G.active i := fun x => by
    cases hx : G.side x with
    | false => exact (hi x hx).1
    | true =>
      have h := hT (T.symm x)
      rw [T.apply_symm_apply, hx] at h
      have h' := hi (T.symm x) (by simpa using h.symm)
      have hs := G.stays i _ h'.1
      rwa [h'.2, T.apply_symm_apply] at hs
  refine ⟨fun _ r => some (i, r), ⟨fun x r j r' he => ?_, fun _ _ => rfl⟩, IsLocallyConstant.const _⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
  exact ⟨hall x, rfl⟩

end Paper3
