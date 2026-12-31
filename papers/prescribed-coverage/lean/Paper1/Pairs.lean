import Paper1.Split

/-!
# Paper 1: small and large connected tests after removing separated pairs (Section 6.4)

`Y` is the set of centers and `p z` is the partner to which the center `z` is matched. The removed
set is `Z = Y ∪ p '' Y`.
-/

namespace Paper1

variable {V : Type*} {G : SimpleGraph V} {W : Set V}

/-- A removed vertex `d` next to `u` belongs to a pair whose center is within two steps of `u`. -/
theorem exists_center {Y : Set V} {p : V → V} (hp : ∀ z ∈ Y, p z ∈ W ∧ G.Adj z (p z)) {u d : V}
    (hu : u ∈ W) (hd : d ∈ Y ∪ p '' Y) (hud : G.Adj u d) :
    ∃ z ∈ Y, (d = z ∨ d = p z) ∧ u ∈ ball G W {z} 2 := by
  rcases hd with hd | ⟨z, hz, rfl⟩
  · exact ⟨d, hd, Or.inl rfl, ball_mono (by omega) (mem_ball_one hu hud.symm)⟩
  · exact ⟨z, hz, Or.inr rfl,
      ball_succ_of_adj (mem_ball_one (hp z hz).1 (hp z hz).2) hu hud.symm⟩

/-- **Large tests.** A connected test with at least `t` vertices keeps the margin `e - 2 m / t`. The
relevant centers are counted by packing disjoint balls of radius `t - 1`. The balls lie in the test enlarged
by the removed vertices next to its components, and their centers are such removed vertices. So a separation
of the centers by more than `2 t` is enough. -/
theorem large_test (hlf : ∀ a ∈ W, {b | b ∈ W ∧ G.Adj a b}.Finite) {e : ℝ}
    {t₀ t m s : ℕ} (hT : CutoffMargin G W e t₀) (ht₀ : t₀ ≤ t) (ht : 1 ≤ t) (hs : 2 * t ≤ s)
    (he : 2 * (m : ℝ) / t ≤ e)
    {Y : Set V} (hYW : Y ⊆ W) {p : V → V} (hp : ∀ z ∈ Y, p z ∈ W ∧ G.Adj z (p z))
    (hret : ∀ z ∈ Y, ∀ E : Finset V, (∀ y ∈ E, y ∈ Y ∧ y ∈ ball G W {z} s) → E.card ≤ m)
    {S : Finset V} {C : Finset (Finset V)} (hS : ∀ x ∈ S, x ∈ W \ (Y ∪ p '' Y))
    (hC : ∀ c ∈ C, IsOddComp G (W \ (Y ∪ p '' Y)) S c)
    (hconn : (G.induce (testSet S C : Set V)).Connected) (hF : t ≤ (testSet S C).card) :
    (e - 2 * m / t) * (testSet S C).card ≤ (S.card : ℝ) - C.card := by
  classical
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Y ∪ p '' Y := ⟨_, rfl⟩
  rw [← hZ] at hS hC
  obtain ⟨F, hF'⟩ : ∃ F, F = testSet S C := ⟨_, rfl⟩
  rw [← hF'] at hconn hF ⊢
  have hFmem : ∀ x, x ∈ F ↔ x ∈ S ∨ ∃ c ∈ C, x ∈ c := fun x => by rw [hF', mem_testSet]
  have hFW : ∀ x ∈ F, x ∈ W ∧ x ∉ Z := fun x hx => by
    rcases (hFmem x).1 hx with hx | ⟨c, hc, hx⟩
    · exact hS x hx
    · exact (hC c hc).sub x hx
  -- `D` consists of the removed vertices next to a selected component
  let nb : V → Finset V := fun a => if h : a ∈ W then (hlf a h).toFinset else ∅
  have hnb : ∀ a ∈ W, ∀ b, b ∈ nb a ↔ b ∈ W ∧ G.Adj a b := fun a ha b => by
    simp only [nb, dif_pos ha, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  let D : Finset V := ((C.biUnion id).biUnion nb).filter (· ∈ Z)
  have hD : ∀ d, d ∈ D ↔ d ∈ Z ∧ d ∈ W ∧ ∃ c ∈ C, ∃ u ∈ c, G.Adj u d := by
    intro d
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
      obtain ⟨u, hu, hd⟩ := Finset.mem_biUnion.1 h1
      obtain ⟨c, hc, huc⟩ := Finset.mem_biUnion.1 hu
      have huc : u ∈ c := huc
      obtain ⟨h3, h4⟩ := (hnb u ((hC c hc).sub u huc).1 d).1 hd
      exact ⟨h2, h3, c, hc, u, huc, h4⟩
    · rintro ⟨h1, h2, c, hc, u, hu, h3⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨u, Finset.mem_biUnion.2 ⟨c, hc, hu⟩,
        (hnb u ((hC c hc).sub u hu).1 d).2 ⟨h2, h3⟩⟩, h1⟩
  -- the enlarged test in `H`
  have hSD : Disjoint S D :=
    Finset.disjoint_left.2 fun x hx hxD => (hS x hx).2 ((hD x).1 hxD).1
  have hC' : ∀ c ∈ C, IsOddComp G W (S ∪ D) c := fun c hc => by
    have h := hC c hc
    refine ⟨h.odd, fun x hx => (h.sub x hx).1, fun x hx hxS => ?_, h.conn,
      fun x hx y hy hxy => ?_⟩
    · rcases Finset.mem_union.1 hxS with h' | h'
      · exact h.disj x hx h'
      · exact (h.sub x hx).2 ((hD x).1 h').1
    · by_cases hyZ : y ∈ Z
      · exact Or.inr (Finset.mem_union_right _ ((hD y).2 ⟨hyZ, hy, c, hc, x, hx, hxy⟩))
      · exact (h.closed x hx y ⟨hy, hyZ⟩ hxy).imp_right (Finset.mem_union_left _)
  have hFD : ∀ x, x ∈ testSet (S ∪ D) C ↔ x ∈ F ∨ x ∈ D := by
    intro x
    rw [mem_testSet, hFmem, Finset.mem_union]
    exact or_right_comm
  have hconn' : (G.induce (testSet (S ∪ D) C : Set V)).Connected := by
    obtain ⟨⟨a, ha⟩⟩ := hconn.nonempty
    refine connected_of_spread ⟨a, (hFD a).2 (Or.inl (Finset.mem_coe.1 ha))⟩ ?_
    rintro q ⟨b, hb, hqb⟩ hstep
    obtain ⟨b', hb', hqb'⟩ : ∃ b' ∈ F, q b' := by
      rcases (hFD b).1 hb with h | h
      · exact ⟨b, h, hqb⟩
      · obtain ⟨_, _, c, hc, u, hu, hub⟩ := (hD b).1 h
        have huF : u ∈ F := (hFmem u).2 (Or.inr ⟨c, hc, hu⟩)
        exact ⟨u, huF, hstep b hb u ((hFD u).2 (Or.inl huF)) hub.symm hqb⟩
    have hqF : ∀ x ∈ F, q x := connected_induct hconn hb' hqb' fun x hx y hy hxy =>
      hstep x ((hFD x).2 (Or.inl hx)) y ((hFD y).2 (Or.inl hy)) hxy
    intro x hx
    rcases (hFD x).1 hx with h | h
    · exact hqF x h
    · obtain ⟨_, _, c, hc, u, hu, hux⟩ := (hD x).1 h
      have huF : u ∈ F := (hFmem u).2 (Or.inr ⟨c, hc, hu⟩)
      exact hstep u ((hFD u).2 (Or.inl huF)) x hx hux (hqF u huF)
  have hcard : (testSet (S ∪ D) C).card = F.card + D.card := by
    have h1 : testSet (S ∪ D) C = F ∪ D := by
      ext x
      rw [hFD, Finset.mem_union]
    rw [h1, Finset.card_union_of_disjoint]
    exact Finset.disjoint_left.2 fun x hx hxD => (hFW x hx).2 ((hD x).1 hxD).1
  have hbig := (hT (S ∪ D) C (fun x hx => (Finset.mem_union.1 hx).elim (fun h => (hS x h).1)
    fun h => ((hD x).1 h).2.1) hC').2 hconn' (by omega)
  rw [hcard, Finset.card_union_of_disjoint hSD] at hbig
  push_cast at hbig
  -- the relevant centers
  have hctr : ∀ d, ∃ z, d ∈ D → z ∈ Y ∧ (d = z ∨ d = p z) := by
    intro d
    by_cases h : d ∈ D
    · have h1 := ((hD d).1 h).1
      rw [hZ] at h1
      rcases h1 with h1 | ⟨z, hz, h2⟩
      · exact ⟨d, fun _ => ⟨h1, Or.inl rfl⟩⟩
      · exact ⟨z, fun _ => ⟨hz, Or.inr h2.symm⟩⟩
    · exact ⟨d, fun h' => absurd h' h⟩
  choose ctr hctr using hctr
  obtain ⟨Rel, hRdef⟩ : ∃ Rel, Rel = D.image ctr := ⟨_, rfl⟩
  have hRel : ∀ z ∈ Rel, z ∈ Y ∧ ∃ d ∈ D, d = z ∨ d = p z := by
    intro z hz
    rw [hRdef] at hz
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨(hctr d hd).1, d, hd, (hctr d hd).2⟩
  have hDRel : D.card ≤ 2 * Rel.card := by
    have h1 : D ⊆ Rel ∪ Rel.image p := by
      intro d hd
      have hm : ctr d ∈ Rel := hRdef ▸ Finset.mem_image_of_mem ctr hd
      rcases (hctr d hd).2 with h | h
      · refine Finset.mem_union_left _ ?_
        rw [h]
        exact hm
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨ctr d, hm, h.symm⟩)
    have h2 := Finset.card_le_card h1
    have h3 := Finset.card_union_le Rel (Rel.image p)
    have h4 := Finset.card_image_le (s := Rel) (f := p)
    omega
  -- a maximal subset of the centers at pairwise distances greater than `s`
  obtain ⟨M, hMR, hMsep, hMmax⟩ : ∃ M ⊆ Rel,
      (∀ z ∈ M, ∀ z' ∈ M, z' ∈ ball G W {z} s → z' = z) ∧
      ∀ z ∈ Rel, ∃ z' ∈ M, z ∈ ball G W {z'} s := by
    obtain ⟨sep, hsepdef⟩ : ∃ sep : Finset V → Prop, ∀ M, sep M ↔
        ∀ z ∈ M, ∀ z' ∈ M, z' ∈ ball G W {z} s → z' = z := ⟨_, fun _ => Iff.rfl⟩
    obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image (Rel.powerset.filter sep) Finset.card
      ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, (hsepdef _).2 (by simp)⟩⟩
    obtain ⟨hM1, hM2⟩ := Finset.mem_filter.1 hM
    have hM2 := (hsepdef M).1 hM2
    have hMR := Finset.mem_powerset.1 hM1
    refine ⟨M, hMR, hM2, fun z hz => ?_⟩
    by_contra hcon
    have hno : ∀ z' ∈ M, z ∉ ball G W {z'} s := fun z' hz' h => hcon ⟨z', hz', h⟩
    have hzM : z ∉ M := fun h => hno z h (mem_ball_self z s)
    have hzW : z ∈ W := hYW (hRel z hz).1
    have hins : insert z M ∈ Rel.powerset.filter sep := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hz hMR),
        (hsepdef _).2 ?_⟩
      intro a ha b hb hab
      rcases Finset.mem_insert.1 ha with ha | ha
      · rcases Finset.mem_insert.1 hb with hb | hb
        · rw [ha, hb]
        · rw [ha] at hab
          exact absurd (ball_symm hzW hab) (hno b hb)
      · rcases Finset.mem_insert.1 hb with hb | hb
        · rw [hb] at hab
          exact absurd hab (hno a ha)
        · exact hM2 a ha b hb hab
    have h1 := hmax _ hins
    rw [Finset.card_insert_of_notMem hzM] at h1
    omega
  have hRelM : Rel.card ≤ m * M.card := by
    have h1 : Rel ⊆ M.biUnion fun z' => Rel.filter fun z => z ∈ ball G W {z'} s := by
      intro z hz
      obtain ⟨z', hz', h⟩ := hMmax z hz
      exact Finset.mem_biUnion.2 ⟨z', hz', Finset.mem_filter.2 ⟨hz, h⟩⟩
    calc Rel.card ≤ (M.biUnion fun z' => Rel.filter fun z => z ∈ ball G W {z'} s).card :=
          Finset.card_le_card h1
      _ ≤ ∑ z' ∈ M, (Rel.filter fun z => z ∈ ball G W {z'} s).card := Finset.card_biUnion_le
      _ ≤ ∑ _z' ∈ M, m := Finset.sum_le_sum fun z' hz' =>
          hret z' (hRel z' (hMR hz')).1 _ fun y hy => by
            obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
            exact ⟨(hRel y h1).1, h2⟩
      _ = m * M.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  -- disjoint balls around removed vertices, inside the enlarged test
  have hpack : t * M.card ≤ F.card + D.card := by
    obtain ⟨F', hF''⟩ : ∃ F', F' = testSet (S ∪ D) C := ⟨_, rfl⟩
    rw [← hF''] at hconn' hcard hFD
    have hu : ∀ z, ∃ d, z ∈ M → d ∈ F' ∧ d ∈ ball G W {z} 1 := by
      intro z
      by_cases hz : z ∈ M
      · obtain ⟨hzY, d, hd, h⟩ := hRel z (hMR hz)
        refine ⟨d, fun _ => ⟨(hFD d).2 (Or.inr hd), ?_⟩⟩
        rcases h with h | h
        · rw [h]
          exact mem_ball_self z 1
        · rw [h]
          exact mem_ball_one (hp z hzY).1 (hp z hzY).2
      · exact ⟨z, fun h => absurd h hz⟩
    choose u hu using hu
    have hB : ∀ z, ∃ B : Finset V, z ∈ M → B ⊆ F' ∧
        (∀ x ∈ B, x ∈ ball G (F' : Set V) {u z} (t - 1)) ∧ t ≤ B.card := by
      intro z
      by_cases hz : z ∈ M
      · obtain ⟨B, h1, h2, h3⟩ := ball_growth hconn' (hu z hz).1 (t - 1)
        exact ⟨B, fun _ => ⟨h1, h2, by omega⟩⟩
      · exact ⟨∅, fun h => absurd h hz⟩
    choose B hB using hB
    have hF1 : (F' : Set V) ⊆ W := fun x hx => by
      rcases (hFD x).1 (Finset.mem_coe.1 hx) with h | h
      · exact (hFW x h).1
      · exact ((hD x).1 h).2.1
    have hdisj : ∀ z ∈ M, ∀ z' ∈ M, z ≠ z' → Disjoint (B z) (B z') := by
      intro z hz z' hz' hne
      rw [Finset.disjoint_left]
      intro x hx hx'
      have h1 := ball_add (hu z hz).2 (ball_mono_left hF1 _ ((hB z hz).2.1 x hx))
      have h2 := ball_add (hu z' hz').2 (ball_mono_left hF1 _ ((hB z' hz').2.1 x hx'))
      have h3 := ball_add h1 (ball_symm (hYW (hRel z' (hMR hz')).1) h2)
      exact hne (hMsep z hz z' hz' (ball_mono (by omega) h3)).symm
    rw [← hcard]
    calc t * M.card = ∑ _z ∈ M, t := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ z ∈ M, (B z).card := Finset.sum_le_sum fun z hz => (hB z hz).2.2
      _ = (M.biUnion B).card := (Finset.card_biUnion hdisj).symm
      _ ≤ F'.card := Finset.card_le_card (Finset.biUnion_subset.2 fun z hz => (hB z hz).1)
  have hfin : (t : ℝ) * D.card ≤ 2 * m * (F.card + D.card) := by
    have h1 : t * D.card ≤ 2 * m * (F.card + D.card) := by
      calc t * D.card ≤ t * (2 * (m * M.card)) :=
            Nat.mul_le_mul_left _ (hDRel.trans (Nat.mul_le_mul_left _ hRelM))
        _ = 2 * m * (t * M.card) := by ring
        _ ≤ 2 * m * (F.card + D.card) := Nat.mul_le_mul_left _ hpack
    exact_mod_cast h1
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have h1 : (D.card : ℝ) ≤ 2 * m / t * (F.card + D.card) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ htpos]
    linarith
  have h2 : 0 ≤ (e - 2 * (m : ℝ) / t) * D.card := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have h3 : (e - 2 * (m : ℝ) / t) * F.card + (e - 2 * (m : ℝ) / t) * D.card =
      e * (F.card + D.card) - 2 * m / t * (F.card + D.card) := by ring
  linarith

variable [TopologicalSpace V]

/-- **Small tests.** Near one center `z₀` the pairs belong to the lift of one matching `μ`. If the
selected components lie within `t` steps of `z₀`, their vertices are matched by that lift. -/
theorem small_test {t : ℕ} {N : ℕ → V → Set V} {lam : V → V → V → V} {μ : V → V}
    (hμ : IsMatchingOn G W μ) {Y : Set V} (hYW : Y ⊆ W) {p : V → V}
    (hp : ∀ z ∈ Y, p z ∈ W ∧ G.Adj z (p z)) (hN : Lift G W N lam) {x z₀ : V} (hx : x ∈ W)
    (hz₀ : z₀ ∈ N (t + 1) x)
    (hcell : ∀ z ∈ Y, z ∈ ball G W {z₀} (t + 2) → z ∈ N (t + 1) x ∧ p z = lam x (μ x) z)
    {S : Finset V} {C : Finset (Finset V)} (hC : ∀ c ∈ C, IsOddComp G (W \ (Y ∪ p '' Y)) S c)
    (hnear : ∀ c ∈ C, ∀ u ∈ c, u ∈ ball G W {z₀} t) : C.card ≤ S.card := by
  classical
  -- every vertex of a selected component lies over a vertex `a u`
  have hover : ∀ n ≤ t + 1, ∀ u ∈ ball G W {z₀} n, ∃ a ∈ W, u ∈ N (t + 1 - n) a := by
    intro n
    induction n with
    | zero =>
      intro _ u hu
      have hu : u = z₀ := hu
      exact ⟨x, hx, by rw [hu]; exact hz₀⟩
    | succ n ih =>
      intro hn u hu
      rcases hu with hu | ⟨huW, y, hy, hyu⟩
      · obtain ⟨a, ha, hua⟩ := ih (by omega) u hu
        exact ⟨a, ha, hN.mono (by omega) _ hua⟩
      · obtain ⟨a, ha, hya⟩ := ih (by omega) y hy
        rw [show t + 1 - n = (t + 1 - (n + 1)) + 1 by omega] at hya
        obtain ⟨b, hb, _, hub⟩ := hN.surj _ a y u ha hya huW hyu
        exact ⟨b, hb, hub⟩
  have hb : ∀ u, ∃ a, (∃ c ∈ C, u ∈ c) → a ∈ W ∧ u ∈ N 1 a := by
    intro u
    by_cases h : ∃ c ∈ C, u ∈ c
    · obtain ⟨c, hc, hu⟩ := h
      obtain ⟨a, ha, h⟩ := hover t (by omega) u (hnear c hc u hu)
      rw [show t + 1 - t = 1 by omega] at h
      exact ⟨a, fun _ => ⟨ha, h⟩⟩
    · exact ⟨u, fun h' => absurd h' h⟩
  choose a ha using hb
  -- the partner of `u` in the lifted matching
  obtain ⟨π, hπdef⟩ : ∃ π : V → V, ∀ u, π u = lam (a u) (μ (a u)) u := ⟨_, fun _ => rfl⟩
  have hπ : ∀ c ∈ C, ∀ u ∈ c, π u ∈ W ∧ G.Adj u (π u) ∧ π u ∈ N 0 (μ (a u)) ∧
      lam (μ (a u)) (a u) (π u) = u := by
    intro c hc u hu
    obtain ⟨haW, huN⟩ := ha u ⟨c, hc, hu⟩
    have h1 := hμ.mem _ haW
    have h2 := hμ.adj _ haW
    have h3 := hN.step 0 _ _ u haW h1 h2 huN
    rw [hπdef]
    exact ⟨hN.sub _ _ h3, hN.adj _ _ u haW h1 h2 huN, h3, hN.back _ _ u haW h1 h2 huN⟩
  -- each selected component sends a pair into the cut
  have hex : ∀ c ∈ C, ∃ u ∈ c, π u ∈ S := by
    intro c hc
    have h := hC c hc
    obtain ⟨u, hu, huc⟩ : ∃ u ∈ c, π u ∉ c := by
      by_contra hcon
      have hmem : ∀ u ∈ c, π u ∈ c := fun u hu => by_contra fun h' => hcon ⟨u, hu, h'⟩
      refine Nat.not_even_iff_odd.2 h.odd (even_card_of_involution hmem
        (fun u hu => ((hπ c hc u hu).2.1).ne') fun u hu => ?_)
      obtain ⟨_, _, h3, h4⟩ := hπ c hc u hu
      have h5 : a (π u) = μ (a u) := hN.disj _ _ _
        (hN.mono (Nat.zero_le 1) _ (ha (π u) ⟨c, hc, hmem u hu⟩).2) h3
      have h6 : μ (a (π u)) = a u := by rw [h5, hμ.invol _ (ha u ⟨c, hc, hu⟩).1]
      rw [hπdef (π u), h6, h5]
      exact h4
    have haW := (ha u ⟨c, hc, hu⟩).1
    obtain ⟨h1, h2, h3, h4⟩ := hπ c hc u hu
    have huZ := (h.sub u hu).2
    have hπb : π u ∈ ball G W {z₀} (t + 1) := ball_succ_of_adj (hnear c hc u hu) h1 h2
    have hπZ : π u ∉ Y ∪ p '' Y := by
      rintro (hY | ⟨z, hz, hzu⟩)
      · -- the partner is a center, so `u` is the other end of its removed pair
        obtain ⟨h5, h6⟩ := hcell _ hY (ball_mono (by omega) hπb)
        have h7 : x = μ (a u) := hN.disj _ _ _ (hN.mono (Nat.zero_le _) _ h5) h3
        have h8 : μ x = a u := by rw [h7, hμ.invol _ haW]
        refine huZ (Or.inr ⟨π u, hY, ?_⟩)
        rw [h6, h8, h7]
        exact h4
      · -- the partner is the other end of a removed pair, so `u` is its center
        have hzb : z ∈ ball G W {z₀} (t + 2) :=
          ball_succ_of_adj hπb (hYW hz) (by rw [← hzu]; exact (hp z hz).2.symm)
        obtain ⟨h5, h6⟩ := hcell z hz hzb
        have hxm := hμ.mem x hx
        have h7 : p z ∈ N 0 (μ x) := by
          rw [h6]
          exact hN.mono (Nat.zero_le t) _ (hN.step t _ _ z hx hxm (hμ.adj x hx) h5)
        rw [← hzu] at h3
        have h8 : μ x = μ (a u) := hN.disj _ _ _ h7 h3
        have h9 : x = a u := by rw [← hμ.invol x hx, h8, hμ.invol _ haW]
        have h10 : lam (μ x) x (p z) = z := by
          rw [h6]
          exact hN.back _ _ z hx hxm (hμ.adj x hx) (hN.mono (by omega) _ h5)
        have h11 : u = z := by
          calc u = lam (μ (a u)) (a u) (π u) := h4.symm
            _ = lam (μ x) x (p z) := by rw [← h9, hzu]
            _ = z := h10
        exact huZ (Or.inl (by rw [h11]; exact hz))
    exact ⟨u, hu, (h.closed u hu (π u) ⟨h1, hπZ⟩ h2).resolve_left huc⟩
  -- different components use different vertices of the cut
  choose f hf hfS using hex
  rw [← Finset.card_attach]
  refine Finset.card_le_card_of_injOn (fun c => π (f c.1 c.2)) (fun c _ => hfS c.1 c.2) ?_
  intro c _ d _ hcd
  have hcd : π (f c.1 c.2) = π (f d.1 d.2) := hcd
  obtain ⟨_, _, h3, h4⟩ := hπ c.1 c.2 _ (hf c.1 c.2)
  obtain ⟨_, _, h3', h4'⟩ := hπ d.1 d.2 _ (hf d.1 d.2)
  rw [hcd] at h3
  have h5 : μ (a (f c.1 c.2)) = μ (a (f d.1 d.2)) := hN.disj _ _ _ h3 h3'
  have h6 : a (f c.1 c.2) = a (f d.1 d.2) := by
    rw [← hμ.invol _ (ha _ ⟨c.1, c.2, hf _ _⟩).1, h5, hμ.invol _ (ha _ ⟨d.1, d.2, hf _ _⟩).1]
  have h7 : f c.1 c.2 = f d.1 d.2 := by
    calc f c.1 c.2 = lam (μ (a (f c.1 c.2))) (a (f c.1 c.2)) (π (f c.1 c.2)) := h4.symm
      _ = lam (μ (a (f d.1 d.2))) (a (f d.1 d.2)) (π (f d.1 d.2)) := by rw [h6, hcd]
      _ = f d.1 d.2 := h4'
  exact Subtype.ext ((hC _ c.2).eq_of_mem (hC _ d.2) (hf c.1 c.2)
    (by rw [h7]; exact hf d.1 d.2))

/-- **Section 6.4.** Removing separated pairs lowers the margin by `2 m / t` and raises the cutoff to
`t`. The last hypothesis says that near each center the pairs come from the lift of one matching. -/
theorem cutoff_after_pairs (hlf : ∀ a ∈ W, {b | b ∈ W ∧ G.Adj a b}.Finite) {e : ℝ}
    {t₀ t m s : ℕ} (hT : CutoffMargin G W e t₀) (ht₀ : t₀ ≤ t) (ht : 1 ≤ t) (hs : 2 * t ≤ s)
    (he : 2 * (m : ℝ) / t ≤ e) {μ : V → V} (hμ : IsMatchingOn G W μ) {Y : Set V} (hYW : Y ⊆ W)
    {p : V → V} (hp : ∀ z ∈ Y, p z ∈ W ∧ G.Adj z (p z))
    (hret : ∀ z ∈ Y, ∀ E : Finset V, (∀ y ∈ E, y ∈ Y ∧ y ∈ ball G W {z} s) → E.card ≤ m)
    (hloc : ∀ z₀ ∈ Y, ∃ (N : ℕ → V → Set V) (lam : V → V → V → V) (x : V),
      Lift G W N lam ∧ x ∈ W ∧ z₀ ∈ N (t + 1) x ∧
      ∀ z ∈ Y, z ∈ ball G W {z₀} (t + 2) → z ∈ N (t + 1) x ∧ p z = lam x (μ x) z) :
    CutoffMargin G (W \ (Y ∪ p '' Y)) (e - 2 * m / t) t := by
  have hconn : ∀ (S : Finset V) (C : Finset (Finset V)), (∀ x ∈ S, x ∈ W \ (Y ∪ p '' Y)) →
      (∀ c ∈ C, IsOddComp G (W \ (Y ∪ p '' Y)) S c) →
      (G.induce (testSet S C : Set V)).Connected →
      (0 : ℝ) * (testSet S C).card ≤ (S.card : ℝ) - C.card := by
    intro S C hS hC hF
    rw [zero_mul]
    by_cases hbig : t ≤ (testSet S C).card
    · refine le_trans ?_ (large_test hlf hT ht₀ ht hs he hYW hp hret hS hC hF hbig)
      exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
    have hle : C.card ≤ S.card := by
      by_cases hrel : ∃ c ∈ C, ∃ u ∈ c, ∃ d ∈ Y ∪ p '' Y, G.Adj u d
      · obtain ⟨c, hc, u, hu, d, hd, hud⟩ := hrel
        obtain ⟨z₀, hz₀, _, huz⟩ := exists_center hp ((hC c hc).sub u hu).1 hd hud
        obtain ⟨N, lam, x, hN, hx, hz₀N, hcell⟩ := hloc z₀ hz₀
        refine small_test hμ hYW hp hN hx hz₀N hcell hC fun c' hc' u' hu' => ?_
        have huF : u ∈ testSet S C := mem_testSet.2 (Or.inr ⟨c, hc, hu⟩)
        have hF1 : (testSet S C : Set V) ⊆ W := fun x hx => by
          rcases mem_testSet.1 (Finset.mem_coe.1 hx) with h | ⟨c, hc, h⟩
          · exact (hS x h).1
          · exact ((hC c hc).sub x h).1
        have h1 := ball_mono_left hF1 _
          (mem_ball_of_connected hF huF (mem_testSet.2 (Or.inr ⟨c', hc', hu'⟩)))
        have hpos : 0 < (testSet S C).card := Finset.card_pos.2 ⟨u, huF⟩
        exact ball_mono (by omega) (ball_add huz h1)
      · refine hT.tutte S C (fun x hx => (hS x hx).1) fun c hc => ?_
        have h := hC c hc
        refine ⟨h.odd, fun x hx => (h.sub x hx).1, h.disj, h.conn, fun x hx y hy hxy => ?_⟩
        exact h.closed x hx y ⟨hy, fun hyZ => hrel ⟨c, hc, x, hx, y, hyZ, hxy⟩⟩ hxy
    have hle' : (C.card : ℝ) ≤ S.card := by exact_mod_cast hle
    linarith
  intro S C hS hC
  refine ⟨?_, fun hF hbig => large_test hlf hT ht₀ ht hs he hYW hp hret hS hC hF hbig⟩
  have h1 := margin_of_connected hconn S C hS hC
  rw [zero_mul] at h1
  have h2 : (C.card : ℝ) ≤ S.card := by linarith
  exact_mod_cast h2

end Paper1
