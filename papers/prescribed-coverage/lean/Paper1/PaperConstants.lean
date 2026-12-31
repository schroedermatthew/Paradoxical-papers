import Paper1.Uniform
import Paper1.Bipartite

/-!
# Paper 1: Lemma 4.1 with its constants (Sections 4.2 and 4.4 to 4.6)

`local_removal` in `Local` states the lemma with some radius and some margin. Here they are the numbers of
the text.

* `lemma41`: the radius `⌊2/e⌋` serves at every point, with a margin that can depend on the point,
* `lemma41_bounded`: the margin `(e²/(12Δ(Δ+1)))²` for signed lists with at most `Δ` members,
* `lemma41_bipartite`: the margin `e³/(2(2+e)²+e³)` for bipartite graphs,
* `lemma41_general`: one point, with the size of `Q` as radius and the margin `min {e/2, γ/(2c)}`.
-/

namespace Paper1

variable {V σ : Type*} [TopologicalSpace V]

/-- The signed list of `v` in `H = G ↾ W`: the labels that are defined at `v` and keep it in `W`. -/
def Labels.signedList (L : Labels V σ) (W : Set V) (v : V) : Set σ :=
  {s | v ∈ L.dom s ∧ L.act s v ∈ W}

theorem Labels.finite_signedList (L : Labels V σ) (W : Set V) (v : V) : (L.signedList W v).Finite :=
  (L.finite v).subset fun _ hs => hs.1

/-- A point with the same labels as `a`, inside `W`, has at most as many neighbors in `W` as there are
members on the signed list of `a`. -/
theorem Labels.ncard_adj_le_signedList (L : Labels V σ) (W : Set V) {z a : V}
    (h : ∀ s, z ∈ L.dom s ↔ a ∈ L.dom s) (h' : ∀ s, a ∈ L.dom s → (L.act s z ∈ W ↔ L.act s a ∈ W)) :
    {b | b ∈ W ∧ L.graph.Adj z b}.ncard ≤ (L.signedList W a).ncard := by
  have h1 : {b | b ∈ W ∧ L.graph.Adj z b} ⊆ (fun s => L.act s z) '' L.signedList W a := by
    rintro b ⟨hb, s, hs, rfl⟩
    exact ⟨s, ⟨(h s).1 hs, (h' s ((h s).1 hs)).1 hb⟩, rfl⟩
  exact (Set.ncard_le_ncard h1 ((L.finite_signedList W a).image _)).trans
    (Set.ncard_image_le (L.finite_signedList W a))

/-- The property of `U`, `M` and `δ` in Lemma 4.1, for the point `x` of `W` and the old margin `e`. -/
structure IsLocalRemoval (L : Labels V σ) (W : Set V) (e : ℝ) (x : V) (U : Set V) (M : ℕ) (δ : ℝ) :
    Prop where
  clopen : IsClopen U
  mem : x ∈ U
  sub : U ⊆ W
  radius_pos : 0 < M
  margin_pos : 0 < δ
  margin_le : δ ≤ e
  removal : ∀ P, IsClopen P → P ⊆ U → ∃ Z, IsClopen Z ∧ P ⊆ Z ∧ Z ⊆ ball L.graph W P M ∧
    (∃ c, IsClopenMatching L Z c ∧ (c '' Z).Finite) ∧ TutteMargin L.graph (W \ Z) δ

theorem IsLocalRemoval.mono {L : Labels V σ} {W : Set V} {e : ℝ} {x : V} {U : Set V} {M M' : ℕ}
    {δ δ' : ℝ} (h : IsLocalRemoval L W e x U M δ) (hM : M ≤ M') (h0 : 0 < δ') (hδ : δ' ≤ δ) :
    IsLocalRemoval L W e x U M' δ' where
  clopen := h.clopen
  mem := h.mem
  sub := h.sub
  radius_pos := h.radius_pos.trans_le hM
  margin_pos := h0
  margin_le := hδ.trans h.margin_le
  removal := fun P hP hPU => by
    obtain ⟨Z, h1, h2, h3, h4, h5⟩ := h.removal P hP hPU
    exact ⟨Z, h1, h2, h3.trans (ball_mono hM), h4, h5.mono hδ⟩

/-- **Lemma 4.1 for one point, with the constants of Sections 4.2 and 4.5.** Let `Q` be a finite set of
whole pairs of a perfect matching of `H = G ↾ W`, such that `H - Q` keeps some margin. By Lemma 3.2(b)
every point of `W` lies in such a set with at most `2/e` elements (`exists_pattern`). Suppose that
the signed lists on the ball `B₁` of radius one around `Q` have at most `D` members, for example that `D`
is the largest size. Then the radius `|Q|` and the margin `textMargin e D |B₁|` serve at every point of
`Q`. -/
theorem lemma41_general (L : Labels V σ) [T2Space V]
    (hbase : ∀ (x : V) (U : Set V), IsOpen U → x ∈ U → ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ U)
    {W : Set V} (hW : IsClopen W) {e : ℝ} (he : 0 < e) (hT : TutteMargin L.graph W e) {m : V → V}
    (hm : IsMatchingOn L.graph W m) {Q : Finset V} (hQW : ∀ q ∈ Q, q ∈ W) (hQm : ∀ q ∈ Q, m q ∈ Q)
    {e' : ℝ} (he' : 0 < e') (hQT : TutteMargin L.graph (W \ (Q : Set V)) e') {D : ℕ}
    (hD : ∀ v ∈ ball L.graph W (Q : Set V) 1, (L.signedList W v).ncard ≤ D) {x : V} (hxQ : x ∈ Q) :
    0 < D ∧ ∃ U, IsLocalRemoval L W e x U Q.card
      (textMargin e D (ball L.graph W (Q : Set V) 1).ncard) := by
  classical
  have hlf : ∀ a ∈ W, {b | b ∈ W ∧ L.graph.Adj a b}.Finite := fun a _ => L.locFinite W a
  have hxW := hQW x hxQ
  have hfin := ball_finite hlf Q.finite_toSet (fun q hq => hQW q (Finset.mem_coe.1 hq))
  have hxB : x ∈ ball L.graph W (Q : Set V) 1 := ball_mono (Nat.zero_le 1) (Finset.mem_coe.2 hxQ)
  obtain ⟨ray, hray, hrem⟩ := exists_removal_of_pattern L hbase hW he hT hm hQW hQm he' hQT hxQ
  -- the partner of `x` gives a label on its list
  have hD0 : 0 < D := by
    obtain ⟨s, hs, h⟩ := hm.adj x hxW
    have h1 : s ∈ L.signedList W x := ⟨hs, by rw [h]; exact hm.mem x hxW⟩
    exact ((Set.ncard_pos (L.finite_signedList W x)).2 ⟨s, h1⟩).trans_le (hD x hxB)
  have hb : (0 : ℝ) < (ball L.graph W (Q : Set V) 1).ncard := by
    exact_mod_cast (Set.ncard_pos (hfin 1).1).2 ⟨x, hxB⟩
  refine ⟨hD0, ?_⟩
  obtain ⟨k, hk⟩ := margin_after_removal_explicit he hT hm hlf hQW hray hD0 hb le_rfl rfl
    (Nat.le_ceil _) rfl
  obtain ⟨U, hU, hxU, hUW, h⟩ := hrem k
  refine ⟨U, hU, hxU, hUW, Finset.card_pos.2 ⟨x, hxQ⟩, textMargin_pos he hD0 hb, textMargin_le he _ _,
    fun P hP hPU => ?_⟩
  obtain ⟨N, lam, A, hH, h1, h2, hZ, hPZ, hZP, hc⟩ := h P hP hPU
  refine ⟨gone Q A, hZ, hPZ, hZP.trans (ball_mono (Nat.sub_le _ _)), hc,
    hk N lam A hH fun a ha z hz => ?_⟩
  have hz0 := hH.isLift.mono (Nat.zero_le 1) a hz
  exact (L.ncard_adj_le_signedList W (h1 a z hz0) (h2 a z hz0)).trans (hD a ha)

/-- **Lemma 4.1 (local removal).** Put `M = ⌊2/e⌋`. Each `x ∈ W` has a clopen neighborhood `U` and a margin
`δ`, both chosen before `P`, such that every clopen `P ⊆ U` lies in a clopen set within distance `M` of `P`
that has a clopen perfect matching with finitely many labels and leaves the margin `δ`. -/
theorem lemma41 (L : Labels V σ) [T2Space V]
    (hbase : ∀ (x : V) (U : Set V), IsOpen U → x ∈ U → ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ U)
    {W : Set V} (hW : IsClopen W) {e : ℝ} (he : 0 < e) (hT : TutteMargin L.graph W e) {x : V}
    (hx : x ∈ W) : ∃ U δ, IsLocalRemoval L W e x U ⌊2 / e⌋₊ δ := by
  classical
  have hlf : ∀ a ∈ W, {b | b ∈ W ∧ L.graph.Adj a b}.Finite := fun a _ => L.locFinite W a
  obtain ⟨m, hm⟩ := exists_matching_of_tutte hlf (hT.tutte he.le)
  obtain ⟨Q, hxQ, _, hQW, hQm, hQc, hQT⟩ := exists_pattern he hT hm hx
  have hfin := ball_finite hlf Q.finite_toSet (fun q hq => hQW q (Finset.mem_coe.1 hq))
  obtain ⟨_, U, hU⟩ := lemma41_general L hbase hW he hT hm hQW hQm (by positivity) hQT
    (D := (hfin 1).1.toFinset.sup fun a => (L.signedList W a).ncard)
    (fun v hv => Finset.le_sup (f := fun a => (L.signedList W a).ncard)
      ((hfin 1).1.mem_toFinset.2 hv)) hxQ
  exact ⟨U, _, hU.mono (Nat.le_floor hQc) hU.margin_pos le_rfl⟩

/-- If the signed lists have at most `Δ` members, there are at most `|Q| (Δ + 1)` vertices within distance
one of `Q`. -/
theorem Labels.ncard_ball_one_le (L : Labels V σ) {W : Set V} {Δ : ℕ}
    (hΔ : ∀ v ∈ W, (L.signedList W v).ncard ≤ Δ) {Q : Finset V} (hQW : ∀ q ∈ Q, q ∈ W) :
    (ball L.graph W (Q : Set V) 1).ncard ≤ Q.card * (Δ + 1) := by
  classical
  have h1 : ball L.graph W (Q : Set V) 1 ⊆
      (Q : Set V) ∪ ⋃ q ∈ Q, {b | b ∈ W ∧ L.graph.Adj q b} := by
    rintro z (hz | ⟨hzW, y, hy, hyz⟩)
    · exact Or.inl hz
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨y, Finset.mem_coe.1 hy, hzW, hyz⟩)
  have h2 : (⋃ q ∈ Q, {b | b ∈ W ∧ L.graph.Adj q b}).Finite :=
    Q.finite_toSet.biUnion fun q _ => L.locFinite W q
  have h3 : ∀ q ∈ Q, {b | b ∈ W ∧ L.graph.Adj q b}.ncard ≤ Δ := fun q hq =>
    (L.ncard_adj_le_signedList W (fun _ => Iff.rfl) fun _ _ => Iff.rfl).trans (hΔ q (hQW q hq))
  calc (ball L.graph W (Q : Set V) 1).ncard
      ≤ ((Q : Set V) ∪ ⋃ q ∈ Q, {b | b ∈ W ∧ L.graph.Adj q b}).ncard :=
        Set.ncard_le_ncard h1 (Q.finite_toSet.union h2)
    _ ≤ (Q : Set V).ncard + (⋃ q ∈ Q, {b | b ∈ W ∧ L.graph.Adj q b}).ncard := Set.ncard_union_le _ _
    _ ≤ Q.card + ∑ q ∈ Q, {b | b ∈ W ∧ L.graph.Adj q b}.ncard := by
        rw [Set.ncard_coe_finset]
        exact Nat.add_le_add_left (Finset.set_ncard_biUnion_le Q _) _
    _ ≤ Q.card + ∑ _q ∈ Q, Δ := Nat.add_le_add_left (Finset.sum_le_sum h3) _
    _ = Q.card * (Δ + 1) := by
        rw [Finset.sum_const, smul_eq_mul]
        ring

/-- **Lemma 4.1 for bounded lists.** If the signed lists in `H` have at most `Δ` members, then the radius
`⌊2/e⌋` and the margin `(e²/(12Δ(Δ+1)))²` serve at every point. -/
theorem lemma41_bounded (L : Labels V σ) [T2Space V]
    (hbase : ∀ (x : V) (U : Set V), IsOpen U → x ∈ U → ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ U)
    {W : Set V} (hW : IsClopen W) {e : ℝ} (he : 0 < e) (hT : TutteMargin L.graph W e) {Δ : ℕ}
    (hΔ : ∀ v ∈ W, (L.signedList W v).ncard ≤ Δ) {x : V} (hx : x ∈ W) :
    ∃ U, IsLocalRemoval L W e x U ⌊2 / e⌋₊ ((e ^ 2 / (12 * Δ * (Δ + 1))) ^ 2) := by
  classical
  have hlf : ∀ a ∈ W, {b | b ∈ W ∧ L.graph.Adj a b}.Finite := fun a _ => L.locFinite W a
  obtain ⟨m, hm⟩ := exists_matching_of_tutte hlf (hT.tutte he.le)
  obtain ⟨Q, hxQ, _, hQW, hQm, hQc, hQT⟩ := exists_pattern he hT hm hx
  have hfin := ball_finite hlf Q.finite_toSet (fun q hq => hQW q (Finset.mem_coe.1 hq))
  obtain ⟨hΔ0, U, hU⟩ := lemma41_general L hbase hW he hT hm hQW hQm (by positivity) hQT
    (fun v hv => hΔ v ((hfin 1).2 hv)) hxQ
  have hΔ1 : (0 : ℝ) < Δ := by exact_mod_cast hΔ0
  have hb : (0 : ℝ) < (ball L.graph W (Q : Set V) 1).ncard := by
    exact_mod_cast (Set.ncard_pos (hfin 1).1).2 ⟨x, ball_mono (Nat.zero_le 1) (Finset.mem_coe.2 hxQ)⟩
  have hb1 : ((ball L.graph W (Q : Set V) 1).ncard : ℝ) ≤ 2 * (Δ + 1) / e := by
    have h1 : ((ball L.graph W (Q : Set V) 1).ncard : ℝ) ≤ Q.card * ((Δ : ℝ) + 1) := by
      exact_mod_cast L.ncard_ball_one_le hΔ hQW
    refine h1.trans ?_
    rw [show 2 * ((Δ : ℝ) + 1) / e = 2 / e * (Δ + 1) by ring]
    exact mul_le_mul_of_nonneg_right hQc (by positivity)
  exact ⟨U, hU.mono (Nat.le_floor hQc) (by positivity)
    ((closed_le_textMargin he (hT.le_one hx) hΔ0).trans (textMargin_anti he hΔ0 le_rfl hb hb1))⟩

/-- **Lemma 4.1 for bipartite graphs.** The radius `⌊2/e⌋` and the margin `e³/(2(2+e)²+e³)` serve at every
point. The signed lists can have any finite lengths, and the sides can be arbitrary sets. -/
theorem lemma41_bipartite (L : Labels V σ) [T2Space V]
    (hbase : ∀ (x : V) (U : Set V), IsOpen U → x ∈ U → ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ U)
    {W : Set V} (hW : IsClopen W) {e : ℝ} (he : 0 < e) (hT : TutteMargin L.graph W e) {Sd : Set V}
    (hbip : ∀ x ∈ W, ∀ y ∈ W, L.graph.Adj x y → (x ∈ Sd ↔ y ∉ Sd)) {x : V} (hx : x ∈ W) :
    ∃ U, IsLocalRemoval L W e x U ⌊2 / e⌋₊ (e ^ 3 / (2 * (2 + e) ^ 2 + e ^ 3)) := by
  have he1 := hT.le_one hx
  obtain ⟨m, Q, ray, hm, hxQ, _, hQm, hQc, hQT, _, hrem⟩ := exists_removal L hbase hW he hT hx
  obtain ⟨k, hk⟩ := margin_after_removal_bipartite (ray := ray) he he1 hT hm hbip hQm
    (Finset.card_pos.2 ⟨x, hxQ⟩) hQc hQT
  obtain ⟨U, hU, hxU, hUW, h⟩ := hrem k
  refine ⟨U, hU, hxU, hUW, Nat.floor_pos.2 ?_, by positivity, ?_, fun P hP hPU => ?_⟩
  · rw [le_div_iff₀ he]
    linarith
  · rw [div_le_iff₀ (by positivity)]
    have h1 : e ^ 2 ≤ 2 * (2 + e) ^ 2 + e ^ 3 := by
      have h2 : 0 < e ^ 3 := by positivity
      nlinarith
    calc e ^ 3 = e * e ^ 2 := by ring
      _ ≤ e * (2 * (2 + e) ^ 2 + e ^ 3) := mul_le_mul_of_nonneg_left h1 he.le
  · obtain ⟨N, lam, A, hH, _, hZ, hPZ, hZP, hc⟩ := h P hP hPU
    exact ⟨gone Q A, hZ, hPZ, hZP, hc, hk N lam A hH⟩

end Paper1
