import Paper1.Split
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Paper 1: how much margin simultaneous removals cost (Section 5.1)
-/

namespace Paper1

variable {V : Type*} {G : SimpleGraph V} {W : Set V}

/-- `A` is a finite union of components of `(G ↾ W) - S`, of either parity. -/
structure IsPart (G : SimpleGraph V) (W : Set V) (S A : Finset V) : Prop where
  sub : ∀ x ∈ A, x ∈ W
  disj : ∀ x ∈ A, x ∉ S
  closed : ∀ x ∈ A, ∀ y ∈ W, G.Adj x y → y ∈ A ∨ y ∈ S

/-- `D` is a finite component of `(G ↾ W) - S`, of either parity. -/
structure IsFinComp (G : SimpleGraph V) (W : Set V) (S D : Finset V) : Prop extends
    IsPart G W S D where
  conn : (G.induce (D : Set V)).Connected

theorem IsFinComp.subset_of_mem {S c d : Finset V} (hc : IsFinComp G W S c) (hd : IsPart G W S d)
    {a : V} (hac : a ∈ c) (had : a ∈ d) : c ⊆ d :=
  connected_induct hc.conn hac had fun u _ y hy huy hud =>
    (hd.closed u hud y (hc.sub y hy) huy).resolve_right (hc.disj y hy)

theorem IsFinComp.eq_of_mem {S c d : Finset V} (hc : IsFinComp G W S c) (hd : IsFinComp G W S d)
    {a : V} (hac : a ∈ c) (had : a ∈ d) : c = d :=
  Finset.Subset.antisymm (hc.subset_of_mem hd.toIsPart hac had)
    (hd.subset_of_mem hc.toIsPart had hac)

/-- **A leaf of a spanning tree.** Removing it from a finite connected graph with at least two vertices
leaves a connected graph, since the remaining tree still spans it. -/
theorem exists_leaf [DecidableEq V] {D : Finset V} (h : (G.induce (D : Set V)).Connected)
    (hD : 2 ≤ D.card) : ∃ v ∈ D, (G.induce ((D.erase v : Finset V) : Set V)).Connected := by
  haveI : Nontrivial (D : Set V) :=
    Finset.one_lt_card_iff_nontrivial.1 hD |>.coe_sort
  obtain ⟨v, hv⟩ := h.exists_connected_induce_compl_singleton_of_finite_nontrivial
  refine ⟨v, Finset.mem_coe.1 v.2, ?_⟩
  have hmem : ∀ u : (({v}ᶜ : Set (D : Set V))), (u : V) ∈ ((D.erase v : Finset V) : Set V) := fun u =>
    Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun e => u.2 (Subtype.ext e), Finset.mem_coe.1 u.1.2⟩)
  refine hv.map (⟨fun u => ⟨u, hmem u⟩, fun h => h⟩ :
    (G.induce (D : Set V)).induce ({v}ᶜ) →g G.induce ((D.erase v : Finset V) : Set V)) ?_
  rintro ⟨u, hu⟩
  obtain ⟨h1, h2⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hu)
  exact ⟨⟨⟨u, Finset.mem_coe.2 h2⟩, fun e => h1 (congrArg Subtype.val e)⟩, rfl⟩

/-- **Counting either parity** (Section 5.1). `𝒟` is any finite selection of finite components after
the cut `S`. A leaf of a spanning tree of each selected even component joins the cut. What is left of
the component is connected and odd, so the margin inequality applies. -/
theorem TutteMargin.either_parity {e : ℝ} (hT : TutteMargin G W e) {S : Finset V}
    {𝒟 : Finset (Finset V)} (hS : ∀ x ∈ S, x ∈ W) (h𝒟 : ∀ D ∈ 𝒟, IsFinComp G W S D) :
    e * ((S.card : ℝ) + ∑ D ∈ 𝒟, (D.card : ℝ)) ≤
      (S.card : ℝ) - (𝒟.filter fun D => Odd D.card).card := by
  classical
  let O := 𝒟.filter fun D => Odd D.card
  let E := 𝒟.filter fun D => ¬Odd D.card
  have hO : ∀ D ∈ O, D ∈ 𝒟 ∧ Odd D.card := fun D hD => Finset.mem_filter.1 hD
  have hE : ∀ D ∈ E, D ∈ 𝒟 ∧ Even D.card := fun D hD =>
    ⟨(Finset.mem_filter.1 hD).1, Nat.not_odd_iff_even.1 (Finset.mem_filter.1 hD).2⟩
  have hne : ∀ D ∈ 𝒟, D.Nonempty := fun D hD => by
    obtain ⟨u⟩ := (h𝒟 D hD).conn.nonempty
    exact ⟨u, Finset.mem_coe.1 u.2⟩
  have heq : ∀ D ∈ 𝒟, ∀ D' ∈ 𝒟, ∀ a ∈ D, a ∈ D' → D = D' := fun D hD D' hD' a ha ha' =>
    (h𝒟 D hD).eq_of_mem (h𝒟 D' hD') ha ha'
  -- the leaves
  have hE2 : ∀ D ∈ E, 2 ≤ D.card := fun D hD => by
    obtain ⟨k, hk⟩ := (hE D hD).2
    have := (hne D (hE D hD).1).card_pos
    omega
  have hleaf : ∀ D : Finset V, ∃ v : D ∈ E → V, ∀ h : D ∈ E, v h ∈ D ∧
      (G.induce ((D.erase (v h) : Finset V) : Set V)).Connected := fun D => by
    by_cases h : D ∈ E
    · obtain ⟨v, h1, h2⟩ := exists_leaf (h𝒟 D (hE D h).1).conn (hE2 D h)
      exact ⟨fun _ => v, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun h' => absurd h' h, fun h' => absurd h' h⟩
  choose v hv using hleaf
  let T : Finset V := E.attach.image fun D => v D.1 D.2
  let R : Finset (Finset V) := E.attach.image fun D => D.1.erase (v D.1 D.2)
  have hT' : ∀ x, x ∈ T ↔ ∃ (D : Finset V) (h : D ∈ E), v D h = x := fun x => by
    simp only [T, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  have hR' : ∀ c, c ∈ R ↔ ∃ (D : Finset V) (h : D ∈ E), D.erase (v D h) = c := fun c => by
    simp only [R, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  have hRodd : ∀ (D : Finset V) (h : D ∈ E), Odd (D.erase (v D h)).card := fun D h => by
    obtain ⟨k, hk⟩ := (hE D h).2
    have := hE2 D h
    rw [Finset.card_erase_of_mem (hv D h).1]
    exact ⟨k - 1, by omega⟩
  have hTS : Disjoint S T := Finset.disjoint_left.2 fun x hxS hxT => by
    obtain ⟨D, h, rfl⟩ := (hT' x).1 hxT
    exact (h𝒟 D (hE D h).1).disj _ (hv D h).1 hxS
  have hTcard : T.card = E.card := by
    rw [← Finset.card_attach (s := E)]
    refine Finset.card_image_of_injective _ fun D D' e => Subtype.ext ?_
    have e : v D.1 D.2 = v D'.1 D'.2 := e
    exact heq _ (hE _ D.2).1 _ (hE _ D'.2).1 _ (hv _ D.2).1 (e ▸ (hv _ D'.2).1)
  have hRinj : Function.Injective fun D : E => D.1.erase (v D.1 D.2) := fun D D' e => Subtype.ext <| by
    have e : D.1.erase (v D.1 D.2) = D'.1.erase (v D'.1 D'.2) := e
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (hRodd D.1 D.2).pos
    exact heq _ (hE _ D.2).1 _ (hE _ D'.2).1 a (Finset.mem_of_mem_erase ha)
      (Finset.mem_of_mem_erase (e ▸ ha))
  have hRcard : R.card = E.card := by
    rw [← Finset.card_attach (s := E)]
    exact Finset.card_image_of_injective _ hRinj
  have hOR : Disjoint O R := Finset.disjoint_left.2 fun c hcO hcR => by
    obtain ⟨D, h, rfl⟩ := (hR' c).1 hcR
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (hRodd D h).pos
    have h1 := heq _ (hO _ hcO).1 _ (hE D h).1 a ha (Finset.mem_of_mem_erase ha)
    exact Finset.notMem_erase (v D h) D ((Finset.ext_iff.1 h1 _).2 (hv D h).1)
  -- sizes
  have hsum : ∑ c ∈ R, (c.card : ℝ) + E.card = ∑ D ∈ E, (D.card : ℝ) := by
    have h1 : ∑ c ∈ R, (c.card : ℝ) = ∑ D ∈ E.attach, ((D.1.erase (v D.1 D.2)).card : ℝ) :=
      Finset.sum_image fun D _ D' _ e => hRinj e
    have h2 : ∑ D ∈ E, (D.card : ℝ) = ∑ D ∈ E.attach, ((D.1.erase (v D.1 D.2)).card + 1 : ℝ) := by
      rw [← Finset.sum_attach]
      refine Finset.sum_congr rfl fun D _ => ?_
      exact_mod_cast (Finset.card_erase_add_one (hv D.1 D.2).1).symm
    rw [h1, h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach]
    simp
  have hsum' : ∑ D ∈ 𝒟, (D.card : ℝ) = ∑ D ∈ O, (D.card : ℝ) + ∑ D ∈ E, (D.card : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  -- the enlarged cut
  have h1 := hT (S ∪ T) (O ∪ R) (fun x hx => (Finset.mem_union.1 hx).elim (hS x) fun hx => by
      obtain ⟨D, h, rfl⟩ := (hT' x).1 hx
      exact (h𝒟 D (hE D h).1).sub _ (hv D h).1) fun c hc => by
    rcases Finset.mem_union.1 hc with hc | hc
    · have h2 := h𝒟 c (hO c hc).1
      refine ⟨(hO c hc).2, h2.sub, fun x hx hx' => ?_, h2.conn, fun x hx y hy hxy =>
        (h2.closed x hx y hy hxy).imp_right (Finset.mem_union_left _)⟩
      rcases Finset.mem_union.1 hx' with hx' | hx'
      · exact h2.disj x hx hx'
      · obtain ⟨D, h, rfl⟩ := (hT' x).1 hx'
        have h3 := heq _ (hO c hc).1 _ (hE D h).1 _ hx (hv D h).1
        exact Nat.not_odd_iff_even.2 (hE D h).2 (h3 ▸ (hO c hc).2)
    · obtain ⟨D, h, rfl⟩ := (hR' c).1 hc
      have h2 := h𝒟 D (hE D h).1
      refine ⟨hRodd D h, fun x hx => h2.sub x (Finset.mem_of_mem_erase hx), fun x hx hx' => ?_,
        (hv D h).2, fun x hx y hy hxy => ?_⟩
      · rcases Finset.mem_union.1 hx' with hx' | hx'
        · exact h2.disj x (Finset.mem_of_mem_erase hx) hx'
        · obtain ⟨D', h', rfl⟩ := (hT' x).1 hx'
          obtain rfl := heq _ (hE D h).1 _ (hE D' h').1 _ (Finset.mem_of_mem_erase hx) (hv D' h').1
          exact Finset.ne_of_mem_erase hx rfl
      · rcases h2.closed x (Finset.mem_of_mem_erase hx) y hy hxy with h3 | h3
        · by_cases hyv : y = v D h
          · exact Or.inr (Finset.mem_union_right _ ((hT' y).2 ⟨D, h, hyv.symm⟩))
          · exact Or.inl (Finset.mem_erase.2 ⟨hyv, h3⟩)
        · exact Or.inr (Finset.mem_union_left _ h3)
  rw [Finset.card_union_of_disjoint hTS, Finset.card_union_of_disjoint hOR,
    Finset.sum_union hOR, hTcard, hRcard] at h1
  push_cast at h1
  rw [hsum', ← hsum]
  have h2 : (S.card : ℝ) + (∑ D ∈ O, (D.card : ℝ) + (∑ c ∈ R, (c.card : ℝ) + E.card)) =
      S.card + E.card + (∑ D ∈ O, (D.card : ℝ) + ∑ c ∈ R, (c.card : ℝ)) := by ring
  rw [h2]
  linarith

/-- A finite union of components is the union of its components. -/
theorem IsPart.exists_components {S : Finset V} : ∀ (n : ℕ) (A : Finset V), A.card ≤ n →
    IsPart G W S A → ∃ 𝒟 : Finset (Finset V), (∀ D ∈ 𝒟, IsFinComp G W S D ∧ D ⊆ A) ∧
      (∀ v ∈ A, ∃ D ∈ 𝒟, v ∈ D) ∧ ∑ D ∈ 𝒟, (D.card : ℝ) = A.card := by
  classical
  intro n
  induction n with
  | zero =>
    intro A hn _
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hn)]
    exact ⟨∅, by simp, by simp, by simp⟩
  | succ n ih =>
    intro A hn h
    rcases A.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact ih ∅ (Nat.zero_le n) h
    obtain ⟨D, hDA, hvD, hconn, hstep⟩ := exists_part (G := G) A hv
    have hD : IsFinComp G W S D := ⟨⟨fun x hx => h.sub x (hDA hx), fun x hx => h.disj x (hDA hx),
      fun x hx y hy hxy => (h.closed x (hDA hx) y hy hxy).imp_left fun hyA => hstep x hx y hyA hxy⟩,
      hconn⟩
    have hrest : IsPart G W S (A \ D) := ⟨fun x hx => h.sub x (Finset.mem_sdiff.1 hx).1,
      fun x hx => h.disj x (Finset.mem_sdiff.1 hx).1, fun x hx y hy hxy =>
        (h.closed x (Finset.mem_sdiff.1 hx).1 y hy hxy).imp_left fun hyA =>
          Finset.mem_sdiff.2 ⟨hyA, fun hyD => (Finset.mem_sdiff.1 hx).2
            (hstep y hyD x (Finset.mem_sdiff.1 hx).1 hxy.symm)⟩⟩
    have hcard := Finset.card_sdiff_add_card_eq_card hDA
    have hDpos : 0 < D.card := Finset.card_pos.2 ⟨v, hvD⟩
    obtain ⟨𝒟, h1, h2, h3⟩ := ih (A \ D) (by omega) hrest
    have hnot : D ∉ 𝒟 := fun hmem => (Finset.mem_sdiff.1 ((h1 D hmem).2 hvD)).2 hvD
    refine ⟨insert D 𝒟, fun D' hD' => ?_, fun u hu => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hD' with rfl | hD'
      · exact ⟨hD, hDA⟩
      · exact ⟨(h1 D' hD').1, (h1 D' hD').2.trans Finset.sdiff_subset⟩
    · by_cases huD : u ∈ D
      · exact ⟨D, Finset.mem_insert_self _ _, huD⟩
      · obtain ⟨D', hD', huD'⟩ := h2 u (Finset.mem_sdiff.2 ⟨hu, huD⟩)
        exact ⟨D', Finset.mem_insert_of_mem hD', huD'⟩
    · rw [Finset.sum_insert hnot, h3]
      exact_mod_cast (Nat.add_comm _ _).trans hcard

/-- The count for a finite union `A` of components and some of its odd components. -/
theorem TutteMargin.either_parity_part {e : ℝ} (hT : TutteMargin G W e) {S A : Finset V}
    {C : Finset (Finset V)} (hS : ∀ x ∈ S, x ∈ W) (h : IsPart G W S A)
    (hC : ∀ c ∈ C, IsOddComp G W S c ∧ c ⊆ A) :
    e * ((S.card : ℝ) + A.card) ≤ (S.card : ℝ) - C.card := by
  classical
  obtain ⟨𝒟, h1, h2, h3⟩ := IsPart.exists_components _ A le_rfl h
  have h4 := hT.either_parity hS fun D hD => (h1 D hD).1
  have h5 : C ⊆ 𝒟.filter fun D => Odd D.card := fun c hc => by
    obtain ⟨hc1, hc2⟩ := hC c hc
    obtain ⟨a, ha⟩ := hc1.nonempty
    obtain ⟨D, hD, haD⟩ := h2 a (hc2 ha)
    obtain rfl : c = D :=
      IsFinComp.eq_of_mem ⟨⟨hc1.sub, hc1.disj, hc1.closed⟩, hc1.conn⟩ (h1 D hD).1 ha haD
    exact Finset.mem_filter.2 ⟨hD, hc1.odd⟩
  have h6 : (C.card : ℝ) ≤ (𝒟.filter fun D => Odd D.card).card := by
    exact_mod_cast Finset.card_le_card h5
  rw [h3] at h4
  linarith

/-- Components that each contain a point of `T` are at most as many as the points of `T`. -/
theorem card_le_of_meet {S T : Finset V} {C : Finset (Finset V)}
    (hC : ∀ c ∈ C, IsOddComp G W S c) (h : ∀ c ∈ C, ∃ u ∈ c, u ∈ T) : C.card ≤ T.card := by
  classical
  choose f hf hfT using fun c (hc : c ∈ C) => h c hc
  rw [← Finset.card_attach]
  refine Finset.card_le_card_of_injOn (fun c => f c.1 c.2) (fun c _ => hfT c.1 c.2) ?_
  intro c _ d _ hcd
  have hcd : f c.1 c.2 = f d.1 d.2 := hcd
  exact Subtype.ext ((hC _ c.2).eq_of_mem (hC _ d.2) (hf c.1 c.2) (hcd ▸ hf d.1 d.2))

/-- **Lemma 5.1 (separated removals).** `H = G ↾ W` and each `H - Z i` have Tutte margin `δ`, and
different sets `Z i` are at distance greater than `2 R + 2` in `H`, where `R ≥ 6 / δ`. Then removing
all of them leaves Tutte margin `δ / 2`. -/
theorem separated_removals {ι : Type*} {Z : ι → Set V} (hZW : ∀ i, Z i ⊆ W) {δ : ℝ} (hδ : 0 < δ)
    (hT : TutteMargin G W δ) (hTi : ∀ i, TutteMargin G (W \ Z i) δ) {R : ℕ} (hR : 6 / δ ≤ R)
    (hsep : ∀ i j, i ≠ j → ∀ a ∈ Z i, ∀ b ∈ Z j, b ∉ ball G W {a} (2 * R + 2)) :
    TutteMargin G (W \ ⋃ i, Z i) (δ / 2) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · intro S C hS hC
    simp only [Set.iUnion_of_empty, Set.diff_empty] at hS hC
    have h1 := hT S C hS hC
    have h2 : 0 ≤ δ * ((S.card : ℝ) + ∑ c ∈ C, (c.card : ℝ)) := by positivity
    linarith
  intro S C hS hC
  obtain ⟨Z', hZ'⟩ : ∃ Z', Z' = ⋃ i, Z i := ⟨_, rfl⟩
  rw [← hZ'] at hS hC
  have hZi : ∀ i, Z i ⊆ Z' := fun i => hZ' ▸ Set.subset_iUnion Z i
  have hRpos : (0 : ℝ) < R := lt_of_lt_of_le (by positivity) hR
  have hR1 : 0 < R := by exact_mod_cast hRpos
  -- a point near two of the sets would join them
  have huniq : ∀ i j x p q, x ∈ ball G W (Z i) p → x ∈ ball G W (Z j) q → p + q ≤ 2 * R + 2 →
      i = j := by
    intro i j x p q hi hj hpq
    by_contra hij
    obtain ⟨a, ha, hxa⟩ := mem_ball_iff.1 hi
    obtain ⟨b, hb, hxb⟩ := mem_ball_iff.1 hj
    exact hsep i j hij a ha b hb
      (ball_mono hpq (ball_add hxa (ball_symm (hZW j hb) hxb)))
  have hidx : ∀ n x, ∃ i, x ∈ ball G W Z' n → x ∈ ball G W (Z i) n := by
    intro n x
    by_cases hx : x ∈ ball G W Z' n
    · obtain ⟨p, hp, hxp⟩ := mem_ball_iff.1 hx
      rw [hZ'] at hp
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hp
      exact ⟨i, fun _ => mem_ball_iff.2 ⟨p, hi, hxp⟩⟩
    · exact ⟨Classical.arbitrary ι, fun h => absurd h hx⟩
  obtain ⟨F, hF⟩ : ∃ F, F = testSet S C := ⟨_, rfl⟩
  have hFmem : ∀ x, x ∈ F ↔ x ∈ S ∨ ∃ c ∈ C, x ∈ c := fun x => by rw [hF, mem_testSet]
  have hFW : ∀ x ∈ F, x ∈ W ∧ x ∉ Z' := fun x hx => by
    rcases (hFmem x).1 hx with hx | ⟨c, hc, hx⟩
    · exact hS x hx
    · exact (hC c hc).sub x hx
  -- a thin layer
  let lay : ℕ → Finset V := fun i =>
    F.filter fun x => x ∈ ball G W Z' (i + 1) ∧ x ∉ ball G W Z' i
  obtain ⟨r, hr, hlay⟩ : ∃ i < R, R * (lay i).card ≤ F.card := by
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.range R) (fun i => (lay i).card)
      ⟨0, Finset.mem_range.2 hR1⟩
    refine ⟨i, Finset.mem_range.1 hi, ?_⟩
    have hdisj : ∀ a ∈ Finset.range R, ∀ a' ∈ Finset.range R, a ≠ a' →
        Disjoint (lay a) (lay a') := by
      intro a _ a' _ haa
      rw [Finset.disjoint_left]
      intro u hua hub
      have h1 := (Finset.mem_filter.1 hua).2
      have h2 := (Finset.mem_filter.1 hub).2
      rcases lt_or_gt_of_ne haa with h | h
      · exact h2.2 (ball_mono (by omega) h1.1)
      · exact h1.2 (ball_mono (by omega) h2.1)
    calc R * (lay i).card = ∑ _a ∈ Finset.range R, (lay i).card := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ ∑ a ∈ Finset.range R, (lay a).card := Finset.sum_le_sum hmin
      _ = ((Finset.range R).biUnion lay).card := (Finset.card_biUnion hdisj).symm
      _ ≤ F.card := Finset.card_le_card
          (Finset.biUnion_subset.2 fun a _ => Finset.filter_subset _ _)
  obtain ⟨T, hTdef⟩ : ∃ T, T = lay r := ⟨_, rfl⟩
  rw [← hTdef] at hlay
  obtain ⟨N₀, hN₀⟩ : ∃ N, N = ball G W Z' r := ⟨_, rfl⟩
  obtain ⟨N₁, hN₁⟩ : ∃ N, N = ball G W Z' (r + 1) := ⟨_, rfl⟩
  have hTmem : ∀ x, x ∈ T ↔ x ∈ F ∧ x ∈ N₁ ∧ x ∉ N₀ := fun x => by
    rw [hTdef, hN₀, hN₁]
    exact Finset.mem_filter
  have hN01 : N₀ ⊆ N₁ := by rw [hN₀, hN₁]; exact ball_mono (Nat.le_succ r)
  have hstep : ∀ x ∈ N₀, ∀ y ∈ W, G.Adj x y → y ∈ N₁ := fun x hx y hy hxy => by
    rw [hN₁]
    rw [hN₀] at hx
    exact ball_succ_of_adj hx hy hxy
  -- the far side of the layer, tested in `H`
  have hfar_step : ∀ c ∈ C, ∀ x ∈ c, x ∉ N₁ → ∀ y ∈ W, G.Adj x y →
      (y ∈ c ∨ y ∈ S) ∧ y ∉ N₀ := by
    intro c hc x hx hxN y hy hxy
    have hxW := ((hC c hc).sub x hx).1
    have hyN : y ∉ N₀ := fun h => hxN (hstep y h x hxW hxy.symm)
    have hyZ : y ∉ Z' := fun h => hyN (by
      rw [hN₀]
      exact ball_mono (Nat.zero_le r) h)
    exact ⟨(hC c hc).closed x hx y ⟨hy, hyZ⟩ hxy, hyN⟩
  let Sf := S.filter (· ∉ N₁) ∪ T
  let Af := F.filter fun x => x ∉ S ∧ x ∉ N₁
  let Cf := C.filter fun c => ∀ x ∈ c, x ∉ N₁
  have hSf : ∀ y, (∃ c ∈ C, y ∈ c ∨ y ∈ S) → y ∉ N₀ → y ∈ Sf ∨ y ∈ Af := by
    rintro y ⟨c, hc, hy⟩ hyN
    have hyF : y ∈ F := (hFmem y).2 (hy.elim (fun h => Or.inr ⟨c, hc, h⟩) Or.inl)
    by_cases hy1 : y ∈ N₁
    · exact Or.inl (Finset.mem_union_right _ ((hTmem y).2 ⟨hyF, hy1, hyN⟩))
    · by_cases hyS : y ∈ S
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hyS, hy1⟩))
      · exact Or.inr (Finset.mem_filter.2 ⟨hyF, hyS, hy1⟩)
  have hfar : δ * ((Sf.card : ℝ) + Af.card) ≤ (Sf.card : ℝ) - Cf.card := by
    refine hT.either_parity_part ?_ ⟨?_, ?_, ?_⟩ ?_
    · intro x hx
      rcases Finset.mem_union.1 hx with hx | hx
      · exact (hS x (Finset.mem_filter.1 hx).1).1
      · exact (hFW x ((hTmem x).1 hx).1).1
    · exact fun x hx => (hFW x (Finset.mem_filter.1 hx).1).1
    · intro x hx hxS
      obtain ⟨_, hx1, hx2⟩ := Finset.mem_filter.1 hx
      rcases Finset.mem_union.1 hxS with h | h
      · exact hx1 (Finset.mem_filter.1 h).1
      · exact hx2 ((hTmem x).1 h).2.1
    · intro x hx y hy hxy
      obtain ⟨hxF, hx1, hx2⟩ := Finset.mem_filter.1 hx
      obtain ⟨c, hc, hxc⟩ := ((hFmem x).1 hxF).resolve_left hx1
      obtain ⟨h1, h2⟩ := hfar_step c hc x hxc hx2 y hy hxy
      exact (hSf y ⟨c, hc, h1⟩ h2).symm
    · intro c hc
      obtain ⟨hcC, hcN⟩ := Finset.mem_filter.1 hc
      have h := hC c hcC
      have hcA : c ⊆ Af := fun x hx =>
        Finset.mem_filter.2 ⟨(hFmem x).2 (Or.inr ⟨c, hcC, hx⟩), h.disj x hx, hcN x hx⟩
      refine ⟨⟨h.odd, fun x hx => (h.sub x hx).1, fun x hx hxS => ?_, h.conn,
        fun x hx y hy hxy => ?_⟩, hcA⟩
      · rcases Finset.mem_union.1 hxS with h' | h'
        · exact h.disj x hx (Finset.mem_filter.1 h').1
        · exact hcN x hx ((hTmem x).1 h').2.1
      · obtain ⟨h1, h2⟩ := hfar_step c hcC x hx (hcN x hx) y hy hxy
        rcases h1 with h1 | h1
        · exact Or.inl h1
        · rcases hSf y ⟨c, hcC, Or.inr h1⟩ h2 with h3 | h3
          · exact Or.inr h3
          · exact absurd h1 (Finset.mem_filter.1 h3).2.1
  -- the near side, tested in `H - Z i` for each `i`
  choose idx hidx using hidx (r + 1)
  have hidx' : ∀ x ∈ N₁, x ∈ ball G W (Z (idx x)) (r + 1) := fun x hx => hidx x (hN₁ ▸ hx)
  have hnear_step : ∀ c ∈ C, ∀ x ∈ c, x ∈ N₀ → ∀ y ∈ W, y ∉ Z (idx x) → G.Adj x y →
      (y ∈ c ∨ y ∈ S) ∧ y ∈ N₁ ∧ idx y = idx x := by
    intro c hc x hx hxN y hy hyZ hxy
    have hx1 := hidx' x (hN01 hxN)
    have hy1 := hstep x hxN y hy hxy
    have hy2 : y ∈ ball G W (Z (idx x)) (r + 1 + 1) := ball_succ_of_adj hx1 hy hxy
    refine ⟨(hC c hc).closed x hx y ⟨hy, fun h => ?_⟩ hxy, hy1,
      huniq _ _ y (r + 1) (r + 1 + 1) (hidx' y hy1) hy2 (by omega)⟩
    rw [hZ'] at h
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 h
    have := huniq j (idx x) y 0 (r + 1 + 1) hj hy2 (by omega)
    exact hyZ (this ▸ hj)
  let Sn := S.filter (· ∈ N₀) ∪ T
  let An := F.filter fun x => x ∉ S ∧ x ∈ N₀
  let Cn := C.filter fun c => ∀ x ∈ c, x ∈ N₀
  let I := (F.filter (· ∈ N₁)).image idx
  have hSnF : ∀ x ∈ Sn, x ∈ F ∧ x ∈ N₁ := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact ⟨(hFmem x).2 (Or.inl h1), hN01 h2⟩
    · exact ⟨((hTmem x).1 hx).1, ((hTmem x).1 hx).2.1⟩
  have hSn : ∀ y, y ∈ F → y ∈ N₁ → y ∈ Sn ∨ y ∈ An := by
    intro y hyF hy1
    by_cases hy0 : y ∈ N₀
    · by_cases hyS : y ∈ S
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hyS, hy0⟩))
      · exact Or.inr (Finset.mem_filter.2 ⟨hyF, hyS, hy0⟩)
    · exact Or.inl (Finset.mem_union_right _ ((hTmem y).2 ⟨hyF, hy1, hy0⟩))
  have hAnSn : ∀ x ∈ An, x ∉ Sn := by
    intro x hx hxS
    obtain ⟨_, hx1, hx2⟩ := Finset.mem_filter.1 hx
    rcases Finset.mem_union.1 hxS with h | h
    · exact hx1 (Finset.mem_filter.1 h).1
    · exact ((hTmem x).1 h).2.2 hx2
  have hneari : ∀ i, δ * (((Sn.filter (idx · = i)).card : ℝ) + (An.filter (idx · = i)).card) ≤
      ((Sn.filter (idx · = i)).card : ℝ) - (Cn.filter fun c => ∀ x ∈ c, idx x = i).card := by
    intro i
    refine (hTi i).either_parity_part ?_ ⟨?_, ?_, ?_⟩ ?_
    · intro x hx
      have h := hFW x (hSnF x (Finset.mem_filter.1 hx).1).1
      exact ⟨h.1, fun h' => h.2 (hZi i h')⟩
    · intro x hx
      have h := hFW x (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1
      exact ⟨h.1, fun h' => h.2 (hZi i h')⟩
    · exact fun x hx hxS =>
        hAnSn x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hxS).1
    · rintro x hx y ⟨hy, hyZ⟩ hxy
      obtain ⟨hxA, rfl⟩ := Finset.mem_filter.1 hx
      obtain ⟨hxF, hx1, hx2⟩ := Finset.mem_filter.1 hxA
      obtain ⟨c, hc, hxc⟩ := ((hFmem x).1 hxF).resolve_left hx1
      obtain ⟨h1, h2, h3⟩ := hnear_step c hc x hxc hx2 y hy hyZ hxy
      have hyF : y ∈ F := (hFmem y).2 (h1.elim (fun h => Or.inr ⟨c, hc, h⟩) Or.inl)
      exact (hSn y hyF h2).symm.imp (fun h => Finset.mem_filter.2 ⟨h, h3⟩)
        fun h => Finset.mem_filter.2 ⟨h, h3⟩
    · intro c hc
      obtain ⟨hcn, hci⟩ := Finset.mem_filter.1 hc
      obtain ⟨hcC, hcN⟩ := Finset.mem_filter.1 hcn
      have h := hC c hcC
      have hcA : ∀ x ∈ c, x ∈ An := fun x hx =>
        Finset.mem_filter.2 ⟨(hFmem x).2 (Or.inr ⟨c, hcC, hx⟩), h.disj x hx, hcN x hx⟩
      refine ⟨⟨h.odd, fun x hx => ⟨(h.sub x hx).1, fun h' => (h.sub x hx).2 (hZi i h')⟩,
        fun x hx hxS => hAnSn x (hcA x hx) (Finset.mem_filter.1 hxS).1, h.conn, ?_⟩,
        fun x hx => Finset.mem_filter.2 ⟨hcA x hx, hci x hx⟩⟩
      rintro x hx y ⟨hy, hyZ⟩ hxy
      obtain ⟨h1, h2, h3⟩ := hnear_step c hcC x hx (hcN x hx) y hy (by rwa [hci x hx]) hxy
      rcases h1 with h1 | h1
      · exact Or.inl h1
      · refine Or.inr (Finset.mem_filter.2 ⟨?_, h3.trans (hci x hx)⟩)
        exact (hSn y ((hFmem y).2 (Or.inl h1)) h2).resolve_right fun h' =>
          (Finset.mem_filter.1 h').2.1 h1
  have hnear : δ * ((Sn.card : ℝ) + An.card) ≤ (Sn.card : ℝ) - Cn.card := by
    have hI : ∀ x, x ∈ F → x ∈ N₁ → idx x ∈ I := fun x hx hx1 =>
      Finset.mem_image_of_mem idx (Finset.mem_filter.2 ⟨hx, hx1⟩)
    have h1 : Sn.card = ∑ i ∈ I, (Sn.filter (idx · = i)).card :=
      Finset.card_eq_sum_card_fiberwise fun x hx => hI x (hSnF x hx).1 (hSnF x hx).2
    have h2 : An.card = ∑ i ∈ I, (An.filter (idx · = i)).card :=
      Finset.card_eq_sum_card_fiberwise fun x hx => by
        obtain ⟨hxF, _, hx2⟩ := Finset.mem_filter.1 hx
        exact hI x hxF (hN01 hx2)
    have h3 : Cn.card ≤ ∑ i ∈ I, (Cn.filter fun c => ∀ x ∈ c, idx x = i).card := by
      refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
      intro c hc
      obtain ⟨hcC, hcN⟩ := Finset.mem_filter.1 hc
      obtain ⟨a, ha⟩ := (hC c hcC).nonempty
      refine Finset.mem_biUnion.2 ⟨idx a, hI a ((hFmem a).2 (Or.inr ⟨c, hcC, ha⟩))
        (hN01 (hcN a ha)), Finset.mem_filter.2 ⟨hc, ?_⟩⟩
      refine (hC c hcC).induct (p := fun x => idx x = idx a) ha rfl fun x hx y hy hxy hxa => ?_
      have hyW := (hC c hcC).sub y hy
      exact (hnear_step c hcC x hx (hcN x hx) y hyW.1 (fun h => hyW.2 (hZi _ h)) hxy).2.2.trans hxa
    have h4 := Finset.sum_le_sum fun i (_ : i ∈ I) => hneari i
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h4
    have h1' : (Sn.card : ℝ) = ∑ i ∈ I, ((Sn.filter (idx · = i)).card : ℝ) := by exact_mod_cast h1
    have h2' : (An.card : ℝ) = ∑ i ∈ I, ((An.filter (idx · = i)).card : ℝ) := by exact_mod_cast h2
    have h3' : (Cn.card : ℝ) ≤ ∑ i ∈ I, ((Cn.filter fun c => ∀ x ∈ c, idx x = i).card : ℝ) := by
      exact_mod_cast h3
    rw [h1', h2']
    linarith
  -- adding up
  have hs1 : Sf.card + Sn.card ≤ S.card + 2 * T.card := by
    have h1 : Sf.card ≤ (S.filter (· ∉ N₁)).card + T.card := Finset.card_union_le _ _
    have h2 : Sn.card ≤ (S.filter (· ∈ N₀)).card + T.card := Finset.card_union_le _ _
    have h3 : (S.filter (· ∉ N₁)).card + (S.filter (· ∈ N₀)).card ≤ S.card := by
      rw [← Finset.card_union_of_disjoint]
      · exact Finset.card_le_card
          (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      · exact Finset.disjoint_left.2 fun x hx hx' =>
          (Finset.mem_filter.1 hx).2 (hN01 (Finset.mem_filter.1 hx').2)
    omega
  have hs2 : F.card ≤ Sf.card + Af.card + (Sn.card + An.card) := by
    refine (Finset.card_le_card (t := (Sf ∪ Af) ∪ (Sn ∪ An)) ?_).trans
      ((Finset.card_union_le _ _).trans
        (add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)))
    intro x hx
    by_cases hx1 : x ∈ N₁
    · exact Finset.mem_union_right _ (Finset.mem_union.2 (hSn x hx hx1))
    · refine Finset.mem_union_left _ (Finset.mem_union.2 ?_)
      by_cases hxS : x ∈ S
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hxS, hx1⟩))
      · exact Or.inr (Finset.mem_filter.2 ⟨hx, hxS, hx1⟩)
  have hs3 : C.card ≤ Cf.card + Cn.card + T.card := by
    let Cm := C.filter fun c => ∃ u ∈ c, u ∈ T
    have hm : Cm.card ≤ T.card :=
      card_le_of_meet (fun c hc => hC c (Finset.mem_filter.1 hc).1)
        fun c hc => (Finset.mem_filter.1 hc).2
    have hsub : C ⊆ Cf ∪ Cn ∪ Cm := by
      intro c hc
      by_cases hmid : ∃ u ∈ c, u ∈ T
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hc, hmid⟩)
      refine Finset.mem_union_left _ (Finset.mem_union.2 ?_)
      have hno : ∀ u ∈ c, u ∈ N₁ → u ∈ N₀ := fun u hu hu1 => by
        by_contra hu0
        exact hmid ⟨u, hu, (hTmem u).2 ⟨(hFmem u).2 (Or.inr ⟨c, hc, hu⟩), hu1, hu0⟩⟩
      by_cases hn : ∃ a ∈ c, a ∈ N₀
      · obtain ⟨a, ha, haN⟩ := hn
        exact Or.inr (Finset.mem_filter.2 ⟨hc, (hC c hc).induct (p := (· ∈ N₀)) ha haN
          fun x _ y hy hxy hxN => hno y hy (hstep x hxN y ((hC c hc).sub y hy).1 hxy)⟩)
      · exact Or.inl (Finset.mem_filter.2 ⟨hc, fun x hx hx1 => hn ⟨x, hx, hno x hx hx1⟩⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (Cf ∪ Cn) Cm
    have h3 := Finset.card_union_le Cf Cn
    omega
  have hs1' : (Sf.card : ℝ) + Sn.card ≤ S.card + 2 * T.card := by exact_mod_cast hs1
  have hs2' : (F.card : ℝ) ≤ Sf.card + Af.card + (Sn.card + An.card) := by exact_mod_cast hs2
  have hs3' : (C.card : ℝ) ≤ Cf.card + Cn.card + T.card := by exact_mod_cast hs3
  have hlay' : (R : ℝ) * T.card ≤ F.card := by exact_mod_cast hlay
  have hthin : 6 * (T.card : ℝ) ≤ δ * F.card := by
    have h1 : 6 / δ * T.card ≤ F.card :=
      (mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg _)).trans hlay'
    rwa [div_mul_eq_mul_div, div_le_iff₀ hδ, mul_comm (F.card : ℝ)] at h1
  have hmul : δ * F.card ≤ δ * (Sf.card + Af.card + (Sn.card + An.card)) :=
    mul_le_mul_of_nonneg_left hs2' hδ.le
  have hsize : (F.card : ℝ) = S.card + ∑ c ∈ C, (c.card : ℝ) := by rw [hF]; exact card_testSet hC
  rw [← hsize]
  linarith

end Paper1
