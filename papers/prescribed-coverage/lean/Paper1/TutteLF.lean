import Paper1.Basic
import Mathlib.Combinatorics.Compactness
import Mathlib.Combinatorics.SimpleGraph.Tutte

/-!
# Tutte's theorem for locally finite graphs

This is the one theorem that the paper cites ([Tut50]) for its local construction. Mathlib has
Tutte's theorem for finite graphs. We apply it to a finite graph around each finite set of vertices,
and pass to the whole graph by compactness (Rado's selection lemma).
-/

namespace Paper1

variable {V : Type*} {G : SimpleGraph V} {W : Set V}

/-- `c` is connected if every property that holds somewhere on `c` and spreads along edges holds on
all of `c`. -/
theorem connected_of_spread {c : Finset V} (hne : c.Nonempty)
    (h : ∀ p : V → Prop, (∃ a ∈ c, p a) → (∀ x ∈ c, ∀ y ∈ c, G.Adj x y → p x → p y) →
      ∀ x ∈ c, p x) : (G.induce (c : Set V)).Connected := by
  obtain ⟨a, ha⟩ := hne
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨a, Finset.mem_coe.2 ha⟩, ?_⟩
  rintro ⟨x, hx⟩
  exact h (fun y => ∀ hy : y ∈ (c : Set V),
      (G.induce (c : Set V)).Reachable ⟨a, Finset.mem_coe.2 ha⟩ ⟨y, hy⟩)
    ⟨a, ha, fun _ => SimpleGraph.Reachable.refl _⟩
    (fun y hy z _ hyz hpy _ => (hpy (Finset.mem_coe.2 hy)).trans
      (SimpleGraph.Adj.reachable hyz)) x (Finset.mem_coe.1 hx) hx

/-- Each finite set of vertices can be matched, by Tutte's theorem for a finite graph around it. -/
theorem finite_cover (hlf : ∀ a ∈ W, {b | b ∈ W ∧ G.Adj a b}.Finite) (h : Tutte G W)
    (F : Finset V) (hFW : ∀ x ∈ F, x ∈ W) :
    ∃ g : V → V, ∀ x ∈ F, g x ∈ W ∧ G.Adj x (g x) ∧ g (g x) = x := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · exact ⟨id, by simp⟩
  -- `K` is `F` together with its neighbors in `W`
  let nb : V → Finset V := fun u => if h : u ∈ W then (hlf u h).toFinset else ∅
  have hnb : ∀ u ∈ W, ∀ y, y ∈ nb u ↔ y ∈ W ∧ G.Adj u y := fun u hu y => by
    simp only [nb, dif_pos hu, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  let K : Finset V := F ∪ F.biUnion nb
  have hFK : ∀ x ∈ F, x ∈ K := fun x hx => Finset.mem_union_left _ hx
  have hKW : ∀ x ∈ K, x ∈ W := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact hFW x h
    · obtain ⟨y, hy, hxy⟩ := Finset.mem_biUnion.1 h
      exact ((hnb y (hFW y hy) x).1 hxy).1
  have hKnb : ∀ x ∈ F, ∀ y ∈ W, G.Adj x y → y ∈ K := fun x hx y hy hxy =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, hx, (hnb x (hFW x hx) y).2 ⟨hy, hxy⟩⟩)
  -- one or two extra vertices make the total even
  obtain ⟨r, hreven⟩ : ∃ r : ℕ, Even (K.card + r) := by
    rcases Nat.even_or_odd K.card with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h.add_one⟩
  let T := {x // x ∈ K} ⊕ Fin r
  -- everything outside `F` becomes one clique
  let Out : T → Prop := fun t =>
    Sum.elim (fun a : {x // x ∈ K} => (a : V) ∉ F) (fun _ => True) t
  let Γ : SimpleGraph T :=
    { Adj := fun t t' => t ≠ t' ∧ ((Out t ∧ Out t') ∨
        ∃ a b : {x // x ∈ K}, t = Sum.inl a ∧ t' = Sum.inl b ∧ G.Adj a b)
      symm := ⟨by
        rintro t t' ⟨h1, h2 | ⟨a, b, h3, h4, h5⟩⟩
        · exact ⟨h1.symm, Or.inl ⟨h2.2, h2.1⟩⟩
        · exact ⟨h1.symm, Or.inr ⟨b, a, h4, h3, h5.symm⟩⟩⟩
      loopless := ⟨fun t h => h.1 rfl⟩ }
  have hTcard : Nat.card T = K.card + r := by
    simp [T, Nat.card_eq_fintype_card]
  let ψ : T → V := fun t => Sum.elim (fun a : {x // x ∈ K} => (a : V)) (fun _ => v₀) t
  have hnotOut : ∀ t, ¬ Out t → ∃ a : {x // x ∈ K}, t = Sum.inl a ∧ (a : V) ∈ F := by
    rintro (a | i) ht
    · exact ⟨a, rfl, not_not.1 ht⟩
    · exact absurd trivial ht
  have hM : ∃ M : Γ.Subgraph, M.IsPerfectMatching := by
    rw [SimpleGraph.tutte]
    intro u hu
    let D := (⊤ : Γ.Subgraph).deleteVerts u
    have hD : ∀ t, t ∈ D.verts ↔ t ∉ u := fun t => by simp [D]
    have hDadj : ∀ s t : D.verts, D.coe.Adj s t ↔ Γ.Adj s t := by
      rintro ⟨s, hs⟩ ⟨t, ht⟩
      have hs' := (hD s).1 hs
      have ht' := (hD t).1 ht
      simp [D, hs', ht']
    have hu' : u.ncard < D.coe.oddComponents.ncard := hu
    -- components that contain a vertex of the clique
    let O₁ : Set D.coe.ConnectedComponent := {c | Odd c.supp.ncard ∧ ∃ t ∈ c.supp, Out t}
    let O₂ : Set D.coe.ConnectedComponent := {c | Odd c.supp.ncard ∧ ∀ t ∈ c.supp, ¬ Out t}
    have hO : D.coe.oddComponents.ncard ≤ O₁.ncard + O₂.ncard := by
      refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      intro c hc
      by_cases h : ∃ t ∈ c.supp, Out t
      · exact Or.inl ⟨hc, h⟩
      · exact Or.inr ⟨hc, fun t ht hO => h ⟨t, ht, hO⟩⟩
    have hO₁ : O₁.ncard ≤ 1 := by
      rw [Set.ncard_le_one (Set.toFinite _)]
      rintro c ⟨_, t, ht, hto⟩ c' ⟨_, t', ht', hto'⟩
      rw [← (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).1 ht,
        ← (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).1 ht']
      by_cases htt : t = t'
      · rw [htt]
      · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
          ((hDadj t t').2 ⟨fun h => htt (Subtype.ext h), Or.inl ⟨hto, hto'⟩⟩)
    have hO₂ : O₂.ncard ≤ u.ncard := by
      let S' : Finset V := K.filter (fun x => ∃ hx : x ∈ K, (Sum.inl ⟨x, hx⟩ : T) ∈ u)
      let φ : D.coe.ConnectedComponent → Finset V := fun c =>
        (Set.toFinite ((fun t : D.verts => ψ t) '' c.supp)).toFinset
      have hφ : ∀ c x, x ∈ φ c ↔ ∃ t ∈ c.supp, ψ (t : T) = x := fun c x => by
        simp only [φ, Set.Finite.mem_toFinset, Set.mem_image]
      have hval : ∀ c ∈ O₂, ∀ t ∈ c.supp, ∃ a : {x // x ∈ K}, (t : T) = Sum.inl a ∧
          (a : V) ∈ F ∧ ψ (t : T) = a := by
        rintro c ⟨_, hc⟩ t ht
        obtain ⟨a, ha, haF⟩ := hnotOut t (hc t ht)
        exact ⟨a, ha, haF, by rw [ha]; rfl⟩
      have hψinj : ∀ c ∈ O₂, ∀ c' ∈ O₂, ∀ t ∈ c.supp, ∀ t' ∈ c'.supp,
          ψ (t : T) = ψ (t' : T) → t = t' := by
        intro c hc c' hc' t ht t' ht' h
        obtain ⟨a, ha, _, h1⟩ := hval c hc t ht
        obtain ⟨a', ha', _, h1'⟩ := hval c' hc' t' ht'
        have : a = a' := Subtype.ext (by rw [← h1, ← h1', h])
        exact Subtype.ext (by rw [ha, ha', this])
      have hcomp : ∀ c ∈ O₂, IsOddComp G W S' (φ c) := by
        intro c hc
        have hcard : (φ c).card = c.supp.ncard := by
          rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
          exact Set.InjOn.ncard_image fun t ht t' ht' h => hψinj c hc c hc t ht t' ht' h
        refine ⟨by rw [hcard]; exact hc.1, ?_, ?_, ?_, ?_⟩
        · intro x hx
          obtain ⟨t, ht, rfl⟩ := (hφ c x).1 hx
          obtain ⟨a, _, haF, h1⟩ := hval c hc t ht
          rw [h1]
          exact hFW _ haF
        · intro x hx hxS
          obtain ⟨t, ht, rfl⟩ := (hφ c x).1 hx
          obtain ⟨a, ha, _, h1⟩ := hval c hc t ht
          obtain ⟨_, hxK, hxu⟩ := Finset.mem_filter.1 hxS
          refine (hD t).1 t.2 ?_
          have e : (Sum.inl ⟨ψ (t : T), hxK⟩ : T) = (t : T) :=
            Eq.trans (congrArg Sum.inl (Subtype.ext h1)) ha.symm
          rwa [e] at hxu
        · refine connected_of_spread ?_ ?_
          · obtain ⟨t, ht⟩ := c.nonempty_supp
            exact ⟨ψ t, (hφ c _).2 ⟨t, ht, rfl⟩⟩
          · rintro p ⟨a, ha, hpa⟩ hstep x hx
            obtain ⟨t, ht, rfl⟩ := (hφ c a).1 ha
            obtain ⟨t', ht', rfl⟩ := (hφ c x).1 hx
            have hreach : D.coe.Reachable t t' := SimpleGraph.ConnectedComponent.exact
              (((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).1 ht).trans
                ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).1 ht').symm)
            obtain ⟨w⟩ := hreach
            clear ha hx ht'
            induction w with
            | nil => exact hpa
            | @cons s s' _ hadj _ ih =>
              have hs' : s' ∈ c.supp := by
                rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ht ⊢
                rw [← ht]
                exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm
              refine ih hs' ?_
              refine hstep _ ((hφ c _).2 ⟨s, ht, rfl⟩) _ ((hφ c _).2 ⟨s', hs', rfl⟩) ?_ hpa
              obtain ⟨_, ⟨ho, _⟩ | ⟨a, b, h1, h2, h3⟩⟩ := (hDadj s s').1 hadj
              · exact absurd ho (hc.2 s ht)
              · rw [h1, h2]
                exact h3
        · intro x hx y hy hxy
          obtain ⟨t, ht, rfl⟩ := (hφ c x).1 hx
          obtain ⟨a, ha, haF, h1⟩ := hval c hc t ht
          rw [h1] at hxy
          have hyK := hKnb a haF y hy hxy
          by_cases hyu : (Sum.inl ⟨y, hyK⟩ : T) ∈ u
          · exact Or.inr (Finset.mem_filter.2 ⟨hyK, hyK, hyu⟩)
          · refine Or.inl ((hφ c y).2 ⟨⟨Sum.inl ⟨y, hyK⟩, (hD _).2 hyu⟩, ?_, rfl⟩)
            have hadj : D.coe.Adj t ⟨Sum.inl ⟨y, hyK⟩, (hD _).2 hyu⟩ := by
              refine (hDadj _ _).2 ⟨?_, Or.inr ⟨a, ⟨y, hyK⟩, ha, rfl, hxy⟩⟩
              intro e
              rw [ha] at e
              exact hxy.ne (congrArg Subtype.val (Sum.inl.inj e))
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ht ⊢
            rw [← ht]
            exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm
      have hφinj : Set.InjOn φ O₂ := by
        intro c hc c' hc' hcc
        obtain ⟨t, ht⟩ := c.nonempty_supp
        obtain ⟨t', ht', e⟩ := (hφ c' (ψ t)).1 (hcc ▸ (hφ c _).2 ⟨t, ht, rfl⟩)
        have e' := hψinj c' hc' c hc t' ht' t ht e
        rw [← (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).1 ht,
          ← (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).1 ht', e']
      have h1 : ((Set.toFinite O₂).toFinset.image φ).card ≤ S'.card := by
        refine h S' _ (fun x hx => hKW x (Finset.mem_filter.1 hx).1) ?_
        intro d hd
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hd
        exact hcomp c ((Set.toFinite O₂).mem_toFinset.1 hc)
      rw [Finset.card_image_of_injOn (by rwa [Set.Finite.coe_toFinset]),
        ← Set.ncard_eq_toFinset_card] at h1
      have h2 : (S' : Set V) ⊆ ψ '' u := by
        intro x hx
        obtain ⟨_, hxK, hxu⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
        exact ⟨_, hxu, rfl⟩
      calc O₂.ncard ≤ S'.card := h1
        _ = (S' : Set V).ncard := (Set.ncard_coe_finset S').symm
        _ ≤ (ψ '' u).ncard := Set.ncard_le_ncard h2 (Set.toFinite _)
        _ ≤ u.ncard := Set.ncard_image_le (Set.toFinite _)
    have hpar := SimpleGraph.odd_ncard_oddComponents (G := D.coe)
    have hverts : D.verts = uᶜ := Set.ext hD
    have hcardD : Nat.card D.verts = uᶜ.ncard := by rw [Nat.card_coe_set_eq, hverts]
    have hsum := Set.ncard_add_ncard_compl u
    rw [hcardD, Nat.odd_iff, Nat.odd_iff] at hpar
    rw [hTcard] at hsum
    rw [Nat.even_iff] at hreven
    omega
  obtain ⟨M, hMp⟩ := hM
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hMp
  choose π hπ hπu using hMp
  have hππ : ∀ t, π (π t) = t := fun t => (hπu (π t) t (hπ t).symm).symm
  have hin : ∀ x (hx : x ∈ F), ∃ b : {x // x ∈ K},
      π (Sum.inl ⟨x, hFK x hx⟩) = Sum.inl b ∧ G.Adj x b := by
    intro x hx
    obtain ⟨_, ⟨ho, _⟩ | ⟨a, b, h1, h2, h3⟩⟩ := (hπ (Sum.inl ⟨x, hFK x hx⟩)).adj_sub
    · exact absurd hx ho
    · refine ⟨b, h2, ?_⟩
      rw [← Sum.inl.inj h1] at h3
      exact h3
  refine ⟨fun x => if hx : x ∈ K then ψ (π (Sum.inl ⟨x, hx⟩)) else x, fun x hx => ?_⟩
  obtain ⟨b, hb1, hb2⟩ := hin x hx
  have e1 : (if hx : x ∈ K then ψ (π (Sum.inl ⟨x, hx⟩)) else x) = b := by
    rw [dif_pos (hFK x hx), hb1]
    rfl
  have e2 : (if hx : (b : V) ∈ K then ψ (π (Sum.inl ⟨b, hx⟩)) else b) = x := by
    rw [dif_pos b.2]
    have h1 : π (Sum.inl b) = Sum.inl ⟨x, hFK x hx⟩ := by rw [← hb1, hππ]
    change ψ (π (Sum.inl b)) = x
    rw [h1]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · change (if hx : x ∈ K then ψ (π (Sum.inl ⟨x, hx⟩)) else x) ∈ W
    rw [e1]
    exact hKW b b.2
  · change G.Adj x (if hx : x ∈ K then ψ (π (Sum.inl ⟨x, hx⟩)) else x)
    rw [e1]
    exact hb2
  · dsimp only
    rw [e1]
    exact e2

/-- **Tutte's theorem for locally finite graphs** [Tut50]. -/
theorem exists_matching_of_tutte (hlf : ∀ a ∈ W, {b | b ∈ W ∧ G.Adj a b}.Finite)
    (h : Tutte G W) : ∃ m, IsMatchingOn G W m := by
  classical
  have hcov : ∀ t : Finset W, ∃ g : V → V,
      ∀ a ∈ t, g a ∈ W ∧ G.Adj (a : V) (g a) ∧ g (g a) = a := fun t => by
    obtain ⟨g, hg⟩ := finite_cover hlf h (t.image (fun a : W => (a : V))) (by
      intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hx
      exact a.2)
    exact ⟨g, fun a ha => hg a (Finset.mem_image_of_mem _ ha)⟩
  choose g hg using hcov
  have hfin : ∀ a : W, Finite {b | b ∈ W ∧ G.Adj (a : V) b} := fun a => (hlf a a.2).to_subtype
  let f : Finset W → ∀ a : W, {b | b ∈ W ∧ G.Adj (a : V) b} := fun t a =>
    if ha : a ∈ t then ⟨g t a, (hg t a ha).1, (hg t a ha).2.1⟩
    else ⟨g {a} a, (hg {a} a (Finset.mem_singleton_self a)).1,
      (hg {a} a (Finset.mem_singleton_self a)).2.1⟩
  obtain ⟨χ, hχ⟩ := Finset.rado_selection f
  have hinv : ∀ a : W, (χ ⟨χ a, (χ a).2.1⟩ : V) = a := by
    intro a
    obtain ⟨b, hb⟩ : ∃ b : W, b = ⟨χ a, (χ a).2.1⟩ := ⟨_, rfl⟩
    have hbv : (b : V) = χ a := by rw [hb]
    rw [← hb]
    obtain ⟨t, hst, ht⟩ := hχ {a, b}
    have hat : a ∈ t := hst (by simp)
    have hbt : b ∈ t := hst (by simp)
    have h1 : (χ a : V) = g t a := by
      rw [ht a (by simp)]
      simp only [f, dif_pos hat]
    have h2 : (χ b : V) = g t b := by
      rw [ht b (by simp)]
      simp only [f, dif_pos hbt]
    rw [h2, hbv, h1]
    exact (hg t a hat).2.2
  refine ⟨fun x => if hx : x ∈ W then (χ ⟨x, hx⟩ : V) else x, ⟨?_, ?_, ?_⟩⟩
  · intro x hx
    simp only [dif_pos hx]
    exact (χ ⟨x, hx⟩).2.1
  · intro x hx
    simp only [dif_pos hx]
    exact (χ ⟨x, hx⟩).2.2
  · intro x hx
    obtain ⟨y, hy⟩ : ∃ y, y = (χ ⟨x, hx⟩ : V) := ⟨_, rfl⟩
    have hyW : y ∈ W := hy ▸ (χ ⟨x, hx⟩).2.1
    have e1 : (if hx : x ∈ W then (χ ⟨x, hx⟩ : V) else x) = y := by rw [dif_pos hx, hy]
    dsimp only
    rw [e1, dif_pos hyW]
    subst hy
    exact hinv ⟨x, hx⟩

end Paper1
