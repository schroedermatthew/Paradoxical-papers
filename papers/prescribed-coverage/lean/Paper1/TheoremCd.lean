import Paper1.PaperDistances
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Paper 1: Theorem C(d), separation alone (Section 6.2)

`theoremC_d_bipartite` and `theoremC_d_bounded` are the two cases of the paper's statement, with the
explicit distances at the end of Section 6.2: `⌈(7/e)^(3^j)⌉` for bipartite graphs, and
`⌈(7Δ(Δ+1)/e)^(4^j)⌉` for signed lists with at most `Δ` members. They follow from the theorems in
`PaperDistances`, because the distances of the recursion are at most as large.
-/

namespace Paper1

open Topology

/-! ### The formulas for the distances -/

/-- The distances for bipartite graphs in Theorem C(d). They depend only on the margin `e`. -/
noncomputable def bipartiteDist (e : ℝ) (j : ℕ) : ℕ :=
  ⌈(7 / e) ^ 3 ^ j⌉₊

/-- The distances for signed lists with at most `Δ` members in Theorem C(d). -/
noncomputable def boundedDist (Δ : ℕ) (e : ℝ) (j : ℕ) : ℕ :=
  ⌈(7 * ((Δ : ℝ) * (Δ + 1)) / e) ^ 4 ^ j⌉₊

/-- For margins up to one the margin of Lemma 4.1 for bipartite graphs is at least `a³/19`. -/
theorem cube_div_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    a ^ 3 / 19 ≤ a ^ 3 / (2 * (2 + a) ^ 2 + a ^ 3) := by
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  have h1 : (2 + a) ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h2 : a ^ 3 ≤ 1 := pow_le_one₀ ha.le ha1
  linarith

/-- The distance `2M + 2R + 2` for the margin `a` is at most `4/a + 12/δ + 4`. -/
theorem stepDist_le {M : ℝ → ℕ} (hM : ∀ a, 0 < a → (M a : ℝ) ≤ 2 / a) {δ : ℝ → ℝ}
    (hδ : ∀ a, 0 < a → 0 < δ a) {e : ℝ} (he : 0 < e) (j : ℕ) :
    (stepDist M δ e (j + 1) : ℝ) ≤ 4 / stepMargin δ e j + 12 / δ (stepMargin δ e j) + 4 := by
  have ha := stepMargin_pos hδ he j
  have h1 := hM _ ha
  have h2 := (Nat.ceil_lt_add_one (div_pos (by norm_num : (0 : ℝ) < 6) (hδ _ ha)).le).le
  change ((2 * M (stepMargin δ e j) + 2 * ⌈6 / δ (stepMargin δ e j)⌉₊ + 2 : ℕ) : ℝ) ≤ _
  push_cast
  have h3 : 4 / stepMargin δ e j = 2 * (2 / stepMargin δ e j) := by ring
  have h4 : 12 / δ (stepMargin δ e j) = 2 * (6 / δ (stepMargin δ e j)) := by ring
  rw [h3, h4]
  linarith

theorem radius_le {a : ℝ} (ha : 0 < a) : (radius a : ℝ) ≤ 2 / a :=
  Nat.floor_le (div_pos two_pos ha).le

/-- **The numbers in Section 6.2.** If `c / a` is raised at most to the power `p` when the margin `a` is
replaced by the next one, then `c / a` is at most `(c / e) ^ p ^ j` before step `j + 1`. -/
theorem stepMargin_growth {δ : ℝ → ℝ} (hδ : ∀ a, 0 < a → 0 < δ a)
    (hδa : ∀ a, 0 < a → a ≤ 1 → δ a ≤ a) {e c : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hc : 0 < c) {p : ℕ}
    (h : ∀ a, 0 < a → a ≤ 1 → c / (δ a / 2) ≤ (c / a) ^ p) (j : ℕ) :
    c / stepMargin δ e j ≤ (c / e) ^ p ^ j := by
  induction j with
  | zero => exact le_of_eq (pow_one _).symm
  | succ j ih =>
    have ha := stepMargin_pos hδ he j
    refine (h _ ha (stepMargin_le hδ hδa he he1 j)).trans ?_
    rw [pow_succ, pow_mul]
    exact pow_le_pow_left₀ (div_pos hc ha).le ih p

/-- **Bipartite graphs.** The next margin is at least `a³/38`, and the distance is at most `236/a³`. With
`c = 6.2` this gives the formula. -/
theorem bipartiteTextDist_le {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) (j : ℕ) :
    bipartiteTextDist e (j + 1) ≤ bipartiteDist e (j + 1) := by
  have hδ : ∀ a, 0 < a → 0 < bipartiteMargin a := fun a => bipartiteMargin_pos
  have hδa : ∀ a, 0 < a → a ≤ 1 → bipartiteMargin a ≤ a := fun a ha _ => bipartiteMargin_le ha
  have hgrow := stepMargin_growth hδ hδa he he1 (c := 6.2) (by norm_num) (p := 3) (fun a ha ha1 => by
    have h1 : a ^ 3 / 38 ≤ bipartiteMargin a / 2 := by
      have := cube_div_le ha ha1
      unfold bipartiteMargin
      linarith
    calc 6.2 / (bipartiteMargin a / 2) ≤ 6.2 / (a ^ 3 / 38) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
      _ = 6.2 * 38 / a ^ 3 := by field_simp
      _ ≤ 6.2 ^ 3 / a ^ 3 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
      _ = (6.2 / a) ^ 3 := (div_pow _ _ _).symm) j
  have ha := stepMargin_pos hδ he j
  have ha1 := stepMargin_le hδ hδa he he1 j
  have h1 := stepDist_le (M := radius) (fun a ha => radius_le ha) hδ he j
  generalize stepMargin bipartiteMargin e j = a at *
  have hp : 0 < a ^ 3 := by positivity
  have h3 : a ^ 3 ≤ a := by
    calc a ^ 3 ≤ a ^ 1 := pow_le_pow_of_le_one ha.le ha1 (by norm_num)
      _ = a := pow_one a
  have h4 : 4 / a ≤ 4 / a ^ 3 := div_le_div_of_nonneg_left (by norm_num) hp h3
  have h5 : (4 : ℝ) ≤ 4 / a ^ 3 := (le_div_iff₀ hp).2 (by nlinarith [pow_le_one₀ (n := 3) ha.le ha1])
  have h6 : 12 / bipartiteMargin a ≤ 228 / a ^ 3 := by
    calc 12 / bipartiteMargin a ≤ 12 / (a ^ 3 / 19) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (cube_div_le ha ha1)
      _ = 228 / a ^ 3 := by field_simp; norm_num
  have h7 : (bipartiteTextDist e (j + 1) : ℝ) ≤ (7 / e) ^ 3 ^ (j + 1) := by
    calc (bipartiteTextDist e (j + 1) : ℝ) ≤ 4 / a + 12 / bipartiteMargin a + 4 := h1
      _ ≤ 4 / a ^ 3 + 228 / a ^ 3 + 4 / a ^ 3 := by linarith
      _ = 236 / a ^ 3 := by ring
      _ ≤ 6.2 ^ 3 / a ^ 3 := div_le_div_of_nonneg_right (by norm_num) hp.le
      _ = (6.2 / a) ^ 3 := (div_pow _ _ _).symm
      _ ≤ ((6.2 / e) ^ 3 ^ j) ^ 3 := pow_le_pow_left₀ (by positivity) hgrow 3
      _ = (6.2 / e) ^ 3 ^ (j + 1) := by rw [← pow_mul, ← pow_succ]
      _ ≤ (7 / e) ^ 3 ^ (j + 1) := pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right (by norm_num) he.le) _
  exact_mod_cast h7.trans (Nat.le_ceil _)

/-- **Bounded lists.** Put `κ = Δ(Δ+1)` and `c³ = 288κ²`, so `10 ≤ c ≤ 7κ`. The next margin is `a⁴/c³`, and the
distance is at most `(1728κ² + 8)/a⁴`. -/
theorem boundedTextDist_le {Δ : ℕ} (hΔ : 0 < Δ) {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) (j : ℕ) :
    boundedTextDist Δ e (j + 1) ≤ boundedDist Δ e (j + 1) := by
  have hΔ1 : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = Δ * (Δ + 1) := ⟨_, rfl⟩
  have hκ2 : 2 ≤ κ := by rw [hκ]; nlinarith
  have hmargin : ∀ a, boundedMargin Δ a = a ^ 4 / (144 * κ ^ 2) := fun a => by
    rw [boundedMargin, mul_assoc, ← hκ]
    field_simp
    ring
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 3 = 288 * κ ^ 2 := by
    refine ⟨(288 * κ ^ 2) ^ ((1 : ℝ) / 3), by positivity, ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hc10 : 10 ≤ c := by
    by_contra h
    have h1 : c ^ 3 < 10 ^ 3 := pow_lt_pow_left₀ (not_le.1 h) hc0.le (by norm_num)
    nlinarith
  have hc7 : c ≤ 7 * κ := by
    by_contra h
    have h1 : (7 * κ) ^ 3 < c ^ 3 := pow_lt_pow_left₀ (not_le.1 h) (by positivity) (by norm_num)
    nlinarith [sq_nonneg κ, mul_nonneg (sq_nonneg κ) (by linarith : (0 : ℝ) ≤ κ - 2)]
  have hδ : ∀ a, 0 < a → 0 < boundedMargin Δ a := fun a => boundedMargin_pos hΔ
  have hδa : ∀ a, 0 < a → a ≤ 1 → boundedMargin Δ a ≤ a := fun a => boundedMargin_le hΔ
  have hgrow := stepMargin_growth hδ hδa he he1 hc0 (p := 4) (fun a ha _ => le_of_eq (by
    rw [hmargin, div_pow, show a ^ 4 / (144 * κ ^ 2) / 2 = a ^ 4 / c ^ 3 by rw [hc]; ring]
    field_simp)) j
  have ha := stepMargin_pos hδ he j
  have ha1 := stepMargin_le hδ hδa he he1 j
  have h1 := stepDist_le (M := radius) (fun a ha => radius_le ha) hδ he j
  generalize stepMargin (boundedMargin Δ) e j = a at *
  have hp : 0 < a ^ 4 := by positivity
  have h3 : a ^ 4 ≤ a := by
    calc a ^ 4 ≤ a ^ 1 := pow_le_pow_of_le_one ha.le ha1 (by norm_num)
      _ = a := pow_one a
  have h4 : 4 / a ≤ 4 / a ^ 4 := div_le_div_of_nonneg_left (by norm_num) hp h3
  have h5 : (4 : ℝ) ≤ 4 / a ^ 4 := (le_div_iff₀ hp).2 (by nlinarith [pow_le_one₀ (n := 4) ha.le ha1])
  have h6 : 12 / boundedMargin Δ a = 1728 * κ ^ 2 / a ^ 4 := by
    rw [hmargin]
    field_simp
    ring
  have h7 : (boundedTextDist Δ e (j + 1) : ℝ) ≤ (7 * (Δ * (Δ + 1)) / e) ^ 4 ^ (j + 1) := by
    rw [← hκ]
    calc (boundedTextDist Δ e (j + 1) : ℝ) ≤ 4 / a + 12 / boundedMargin Δ a + 4 := h1
      _ ≤ 4 / a ^ 4 + 1728 * κ ^ 2 / a ^ 4 + 4 / a ^ 4 := by rw [h6]; linarith
      _ = (1728 * κ ^ 2 + 8) / a ^ 4 := by ring
      _ ≤ c ^ 4 / a ^ 4 := by
          refine div_le_div_of_nonneg_right ?_ hp.le
          rw [show c ^ 4 = c ^ 3 * c by ring, hc]
          nlinarith [mul_nonneg (sq_nonneg κ) (by linarith : (0 : ℝ) ≤ c - 10)]
      _ = (c / a) ^ 4 := (div_pow _ _ _).symm
      _ ≤ ((c / e) ^ 4 ^ j) ^ 4 := pow_le_pow_left₀ (by positivity) hgrow 4
      _ = (c / e) ^ 4 ^ (j + 1) := by rw [← pow_mul, ← pow_succ]
      _ ≤ (7 * κ / e) ^ 4 ^ (j + 1) := pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right hc7 he.le) _
  exact (Nat.cast_le (α := ℝ)).1 (h7.trans (Nat.le_ceil _))

/-! ### The two cases -/

section Statements

variable {V ι : Type*} [TopologicalSpace V]

/-- On a nonempty space a Tutte margin is at most one. -/
theorem margin_le_one {G : SimpleGraph V} (x₀ : V) {e : ℝ} (he : 0 < e) (hT : T G e 1) : e ≤ 1 :=
  ((cutoffMargin_one_iff he.le).1 (T_iff.1 hT)).le_one (Set.mem_univ x₀)

/-- **Theorem C(d) (separation alone), bipartite graphs.** `V` is a second countable Hausdorff space
with a clopen base, the labels satisfy (LS), and `G` is bipartite with Tutte margin `e > 0`. The
sets `K 1, K 2, …` are closed, and distinct points of `K j` are at distance greater than
`⌈(7 / e) ^ 3 ^ j⌉`. Then an open set `U` containing all the `K j` has a clopen matching, and the
graph on the complement of `U` has an ordinary perfect matching. The distances depend only on `e`.
Nothing is assumed about the topology of the sides or about the lengths of the lists. -/
theorem theoremC_d_bipartite [T2Space V] [SecondCountableTopology V]
    (hbase : TopologicalSpace.IsTopologicalBasis {C : Set V | IsClopen C})
    (h : ι → PartialHomeomorph V V) (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h)
    (hbip : (labelGraph h).IsBipartite) {e : ℝ} (he : 0 < e) (hT : T (labelGraph h) e 1)
    (K : ℕ → Set V) (hK : ∀ j, IsClosed (K (j + 1)))
    (hsep : ∀ j, ∀ x ∈ K (j + 1), ∀ y ∈ K (j + 1), x ≠ y →
      (bipartiteDist e (j + 1) : ℕ∞) < (labelGraph h).edist x y) :
    ∃ U, IsOpen U ∧ (∀ j, K (j + 1) ⊆ U) ∧ (∃ P, ClopenMatchingOn h U P) ∧
      ∃ M : ((labelGraph h).induce Uᶜ).Subgraph, M.IsPerfectMatching := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨x₀⟩⟩
  · exact empty_case h
  refine theoremC_d_bipartite_text hbase h hne hLS hbip he hT K hK fun j x hx y hy hxy =>
    lt_of_le_of_lt ?_ (hsep j x hx y hy hxy)
  exact_mod_cast bipartiteTextDist_le he (margin_le_one x₀ he hT) j

/-- **Theorem C(d) (separation alone), bounded lists.** As `theoremC_d_bipartite`, for a graph that
need not be bipartite, when every signed list has at most `Δ` members. The distances are
`⌈(7 * (Δ * (Δ + 1)) / e) ^ 4 ^ j⌉`. They depend only on `e` and `Δ`. -/
theorem theoremC_d_bounded [T2Space V] [SecondCountableTopology V]
    (hbase : TopologicalSpace.IsTopologicalBasis {C : Set V | IsClopen C})
    (h : ι → PartialHomeomorph V V) (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h)
    {Δ : ℕ} (hΔ : ∀ v, {s | v ∈ signedDom h s}.encard ≤ Δ) {e : ℝ} (he : 0 < e)
    (hT : T (labelGraph h) e 1) (K : ℕ → Set V) (hK : ∀ j, IsClosed (K (j + 1)))
    (hsep : ∀ j, ∀ x ∈ K (j + 1), ∀ y ∈ K (j + 1), x ≠ y →
      (boundedDist Δ e (j + 1) : ℕ∞) < (labelGraph h).edist x y) :
    ∃ U, IsOpen U ∧ (∀ j, K (j + 1) ⊆ U) ∧ (∃ P, ClopenMatchingOn h U P) ∧
      ∃ M : ((labelGraph h).induce Uᶜ).Subgraph, M.IsPerfectMatching := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨x₀⟩⟩
  · exact empty_case h
  have hΔ0 : 0 < Δ := by
    obtain ⟨m, hm⟩ := exists_matching_of_tutte (G := labelGraph h) (W := Set.univ)
      (fun a _ => by
        rw [← signed_graph h hne hLS]
        exact (signed h hne hLS).locFinite Set.univ a)
      (((cutoffMargin_one_iff he.le).1 (T_iff.1 hT)).tutte he.le)
    have h1 := hm.adj x₀ (Set.mem_univ _)
    rw [← signed_graph h hne hLS] at h1
    obtain ⟨s, hs, _⟩ := h1
    rcases Nat.eq_zero_or_pos Δ with rfl | h2
    · have h3 : {s | x₀ ∈ signedDom h s} = ∅ := Set.encard_eq_zero.1 (le_antisymm (hΔ x₀) zero_le)
      exact absurd (show s ∈ {s | x₀ ∈ signedDom h s} from hs) (by rw [h3]; exact Set.notMem_empty s)
    · exact h2
  refine theoremC_d_bounded_text hbase h hne hLS hΔ he hT K hK fun j x hx y hy hxy =>
    lt_of_le_of_lt ?_ (hsep j x hx y hy hxy)
  exact_mod_cast boundedTextDist_le hΔ0 he (margin_le_one x₀ he hT) j

/-- If the prescribed sets cover `V`, the clopen matching is everywhere. This applies to the
conclusions of `theoremC_d_bipartite` and `theoremC_d_bounded`. -/
theorem everywhere_of_cover {h : ι → PartialHomeomorph V V} {K : ℕ → Set V}
    (hcov : ⋃ j, K (j + 1) = Set.univ)
    (H : ∃ U, IsOpen U ∧ (∀ j, K (j + 1) ⊆ U) ∧ (∃ P, ClopenMatchingOn h U P) ∧
      ∃ M : ((labelGraph h).induce Uᶜ).Subgraph, M.IsPerfectMatching) :
    ∃ P : ι → Set V, (∀ i, P i ⊆ (h i).source ∧ IsClopen (P i) ∧ IsClopen (h i '' P i)) ∧
      ∀ v, ∃! s, v ∈ piece h P s := by
  obtain ⟨U, _, hKU, ⟨P, hP⟩, _⟩ := H
  have hU : U = Set.univ := Set.eq_univ_of_univ_subset (hcov ▸ Set.iUnion_subset hKU)
  subst hU
  exact ⟨P, hP.everywhere⟩

/-- **Closed partial transversals.** Their points lie in different components, so every distance
condition holds. In (b) such sets had to be compact. -/
theorem theoremC_d_transversals [T2Space V] [SecondCountableTopology V]
    (hbase : TopologicalSpace.IsTopologicalBasis {C : Set V | IsClopen C})
    (h : ι → PartialHomeomorph V V) (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h)
    (hbd : (labelGraph h).IsBipartite ∨ ∃ Δ : ℕ, ∀ v, {s | v ∈ signedDom h s}.encard ≤ Δ) {e : ℝ}
    (he : 0 < e) (hT : T (labelGraph h) e 1) (K : ℕ → Set V) (hK : ∀ j, IsClosed (K (j + 1)))
    (hKt : ∀ j, IsPartialTransversal (labelGraph h) (K (j + 1))) :
    ∃ U, IsOpen U ∧ (∀ j, K (j + 1) ⊆ U) ∧ (∃ P, ClopenMatchingOn h U P) ∧
      ∃ M : ((labelGraph h).induce Uᶜ).Subgraph, M.IsPerfectMatching := by
  have hfar : ∀ j, ∀ x ∈ K (j + 1), ∀ y ∈ K (j + 1), x ≠ y → ∀ s : ℕ,
      (s : ℕ∞) < (labelGraph h).edist x y := by
    intro j x hx y hy hxy s
    have h1 : ¬(labelGraph h).Reachable x y := fun h2 => hxy (hKt j x hx y hy h2)
    rw [SimpleGraph.edist_eq_top_of_not_reachable h1]
    exact ENat.coe_lt_top s
  rcases hbd with hb | ⟨Δ, hΔ⟩
  · exact theoremC_d_bipartite hbase h hne hLS hb he hT K hK fun j x hx y hy hxy =>
      hfar j x hx y hy hxy _
  · exact theoremC_d_bounded hbase h hne hLS hΔ he hT K hK fun j x hx y hy hxy =>
      hfar j x hx y hy hxy _

end Statements

end Paper1
