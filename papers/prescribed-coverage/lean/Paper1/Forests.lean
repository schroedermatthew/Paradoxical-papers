import Paper1.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Paper 1: neighbors in a forest (Section 1.2 and the end of Section 9.4)
-/

namespace Paper1

variable {V : Type*} {G : SimpleGraph V} {A : Set V}

/-- **The count in a forest** (end of Section 9.4). In a forest with two sides let `F` be a finite set
on one side, all of whose vertices have exactly `d ≥ 1` neighbors. The graph on `F` and its neighbors
has `d|F|` edges, and if `b` is the number of its components, then `|N(F)| = (d - 1)|F| + b`. -/
theorem ncard_neighbors_of_isAcyclic (hG : G.IsAcyclic) (hbip : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    {F : Finset V} (hF : ∀ x ∈ F, x ∈ A) {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ x ∈ F, {y | G.Adj x y}.ncard = d) :
    (G.induce ((F : Set V) ∪ {y | ∃ x ∈ F, G.Adj x y})).edgeSet.ncard = d * F.card ∧
    {y | ∃ x ∈ F, G.Adj x y}.ncard = (d - 1) * F.card +
      Nat.card (G.induce ((F : Set V) ∪ {y | ∃ x ∈ F, G.Adj x y})).ConnectedComponent := by
  classical
  have hfin : ∀ x ∈ F, {y | G.Adj x y}.Finite := fun x hx =>
    Set.finite_of_ncard_ne_zero (by rw [hdeg x hx]; omega)
  obtain ⟨N, hNdef⟩ : ∃ N : Set V, N = {y | ∃ x ∈ F, G.Adj x y} := ⟨_, rfl⟩
  rw [← hNdef]
  have hN : N.Finite := by
    have h : N = ⋃ x ∈ F, {y | G.Adj x y} := by
      rw [hNdef]
      ext y
      simp
    rw [h]
    exact F.finite_toSet.biUnion fun x hx => hfin x (Finset.mem_coe.1 hx)
  have hNA : ∀ y ∈ N, y ∉ A := by
    rw [hNdef]
    rintro y ⟨x, hx, hxy⟩
    exact (hbip x y hxy).1 (hF x hx)
  have hU : ((F : Set V) ∪ N).Finite := F.finite_toSet.union hN
  haveI : Finite ((F : Set V) ∪ N : Set V) := hU.to_subtype
  -- the number of vertices
  have h1 : Nat.card ((F : Set V) ∪ N : Set V) = F.card + N.ncard := by
    rw [Nat.card_coe_set_eq, Set.ncard_union_eq ?_ F.finite_toSet hN, Set.ncard_coe_finset]
    exact Set.disjoint_left.2 fun y hy hy' => hNA y hy' (hF y (Finset.mem_coe.1 hy))
  -- the number of edges
  have h2 : (G.induce ((F : Set V) ∪ N)).edgeSet.ncard = d * F.card := by
    let L : V → Finset V := fun x => if h : x ∈ F then (hfin x h).toFinset else ∅
    have hL : ∀ x ∈ F, ∀ y, y ∈ L x ↔ G.Adj x y := fun x hx y => by
      simp only [L, dif_pos hx, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    have hLc : ∀ x ∈ F, (L x).card = d := fun x hx => by
      rw [← hdeg x hx, Set.ncard_eq_toFinset_card _ (hfin x hx)]
      simp only [L, dif_pos hx]
    let φ : (Σ _ : V, V) → Sym2 V := fun q => s(q.1, q.2)
    have hφ : Set.InjOn φ (F.sigma L : Set (Σ _ : V, V)) := by
      rintro ⟨x, y⟩ hx ⟨x', y'⟩ hx' e
      obtain ⟨hxF, hxy⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hx)
      obtain ⟨hxF', hxy'⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hx')
      have e' : s(x, y) = s(x', y') := e
      rcases Sym2.eq_iff.1 e' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd (hF y hxF') ((hbip _ _ ((hL _ hxF _).1 hxy)).1 (hF _ hxF))
    have himg : Sym2.map Subtype.val '' (G.induce ((F : Set V) ∪ N)).edgeSet =
        φ '' (F.sigma L : Set (Σ _ : V, V)) := by
      ext z
      constructor
      · rintro ⟨z, hz, rfl⟩
        induction z using Sym2.ind with
        | _ a b =>
          obtain ⟨a, ha⟩ := a
          obtain ⟨b, hb⟩ := b
          have hab : G.Adj a b := hz
          -- the endpoint in `A` belongs to `F`
          have hmem : ∀ c ∈ (F : Set V) ∪ N, c ∈ A → c ∈ F := fun c hc hcA =>
            hc.elim (fun h => Finset.mem_coe.1 h) fun h => absurd hcA (hNA c h)
          by_cases haA : a ∈ A
          · have haF := hmem a ha haA
            exact ⟨⟨a, b⟩, Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨haF, (hL a haF b).2 hab⟩), rfl⟩
          · have hbA : b ∈ A := by
              by_contra hbA
              exact haA ((hbip a b hab).2 hbA)
            have hbF := hmem b hb hbA
            exact ⟨⟨b, a⟩, Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨hbF, (hL b hbF a).2 hab.symm⟩),
              Sym2.eq_swap⟩
      · rintro ⟨⟨x, y⟩, hx, rfl⟩
        obtain ⟨hxF, hxy⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hx)
        have hadj := (hL x hxF y).1 hxy
        have hyN : y ∈ N := by
          rw [hNdef]
          exact ⟨x, hxF, hadj⟩
        exact ⟨s(⟨x, Or.inl (Finset.mem_coe.2 hxF)⟩, ⟨y, Or.inr hyN⟩), hadj, rfl⟩
    rw [← Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective), himg,
      hφ.ncard_image, Set.ncard_coe_finset, Finset.card_sigma, Finset.sum_congr rfl hLc,
      Finset.sum_const, smul_eq_mul, mul_comm]
  refine ⟨h2, ?_⟩
  have h3 := (hG.induce ((F : Set V) ∪ N)).ncard_edgeSet_add_card_connectedComponent
  rw [h1, h2] at h3
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h4 : (d' + 1) * F.card = d' * F.card + F.card := by ring
  omega

/-- **The remark on Marks's graphs** (Section 1.2). In a forest with two sides in which every vertex has
`d ≥ 1` neighbors, a nonempty finite set `E` on one side has at least `(d - 1)|E| + 1` neighbors. -/
theorem le_ncard_neighbors_of_isAcyclic (hG : G.IsAcyclic)
    (hbip : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ x, {y | G.Adj x y}.ncard = d) {E : Finset V} (hE : E.Nonempty)
    (hEA : (∀ x ∈ E, x ∈ A) ∨ ∀ x ∈ E, x ∉ A) :
    (d - 1) * E.card + 1 ≤ {y | ∃ x ∈ E, G.Adj x y}.ncard := by
  have key : ∀ B : Set V, (∀ x y, G.Adj x y → (x ∈ B ↔ y ∉ B)) → (∀ x ∈ E, x ∈ B) →
      (d - 1) * E.card + 1 ≤ {y | ∃ x ∈ E, G.Adj x y}.ncard := by
    intro B hB hEB
    rw [(ncard_neighbors_of_isAcyclic hG hB hEB hd fun x _ => hdeg x).2]
    obtain ⟨x, hx⟩ := hE
    have hfin : ((E : Set V) ∪ {y | ∃ x ∈ E, G.Adj x y}).Finite := by
      refine E.finite_toSet.union ?_
      have h : {y | ∃ x ∈ E, G.Adj x y} = ⋃ x ∈ E, {y | G.Adj x y} := by
        ext y
        simp
      rw [h]
      exact E.finite_toSet.biUnion fun x _ =>
        Set.finite_of_ncard_ne_zero (by rw [hdeg x]; omega)
    haveI := hfin.to_subtype
    haveI : Nonempty ((E : Set V) ∪ {y | ∃ x ∈ E, G.Adj x y} : Set V) :=
      ⟨⟨x, Or.inl (Finset.mem_coe.2 hx)⟩⟩
    exact Nat.add_le_add_left Nat.card_pos _
  rcases hEA with h | h
  · exact key A hbip h
  · refine key Aᶜ (fun x y hxy => ?_) h
    have h1 := hbip x y hxy
    simp only [Set.mem_compl_iff, not_not]
    exact ⟨fun h2 => by_contra fun h3 => h2 (h1.2 h3), fun h2 h3 => (h1.1 h3) h2⟩

end Paper1
