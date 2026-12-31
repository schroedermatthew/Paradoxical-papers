import Paper1.Recursion

/-!
# Paper 1: Theorem C(d) with the distances chosen as in Section 6.2

With `M` and `δ` from Lemma 4.1 for the current margin `a`, put `R = ⌈6/δ⌉`, `s = 2M + 2R + 2` and
`a_next = δ/2`. The formulas for the distances are in `TheoremCd`.
-/

namespace Paper1

/-- The margins before the successive steps of Section 6.2. The first one is `e`, and the next one is
`δ(a)/2`, where `δ(a)` is the margin that Lemma 4.1 gives for `a`. -/
noncomputable def stepMargin (δ : ℝ → ℝ) (e : ℝ) : ℕ → ℝ
  | 0 => e
  | j + 1 => δ (stepMargin δ e j) / 2

/-- The distance `s_j = 2M + 2R + 2` of Section 6.2, for `j ≥ 1`. Here `M` and `δ` belong to the margin
before step `j`, and `R = ⌈6/δ⌉`. -/
noncomputable def stepDist (M : ℝ → ℕ) (δ : ℝ → ℝ) (e : ℝ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => 2 * M (stepMargin δ e j) + 2 * ⌈6 / δ (stepMargin δ e j)⌉₊ + 2

theorem stepMargin_pos {δ : ℝ → ℝ} (hδ : ∀ a, 0 < a → 0 < δ a) {e : ℝ} (he : 0 < e) :
    ∀ j, 0 < stepMargin δ e j
  | 0 => he
  | j + 1 => half_pos (hδ _ (stepMargin_pos hδ he j))

theorem stepMargin_le {δ : ℝ → ℝ} (hδ : ∀ a, 0 < a → 0 < δ a) (hδa : ∀ a, 0 < a → a ≤ 1 → δ a ≤ a)
    {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) : ∀ j, stepMargin δ e j ≤ 1
  | 0 => he1
  | j + 1 => by
    have h1 := stepMargin_pos hδ he j
    have h2 := hδa _ h1 (stepMargin_le hδ hδa he he1 j)
    have h3 := stepMargin_le hδ hδa he he1 j
    have h4 := hδ _ h1
    change δ (stepMargin δ e j) / 2 ≤ 1
    linarith

/-- The radius of Lemma 4.1 for the margin `a`. -/
noncomputable def radius (a : ℝ) : ℕ := ⌊2 / a⌋₊

/-- The margin that Lemma 4.1 leaves in bipartite graphs with margin `a`. -/
noncomputable def bipartiteMargin (a : ℝ) : ℝ := a ^ 3 / (2 * (2 + a) ^ 2 + a ^ 3)

/-- The margin that Lemma 4.1 leaves in graphs with margin `a` and signed lists with at most `Δ`
members. -/
noncomputable def boundedMargin (Δ : ℕ) (a : ℝ) : ℝ := (a ^ 2 / (12 * Δ * (Δ + 1))) ^ 2

theorem bipartiteMargin_pos {a : ℝ} (ha : 0 < a) : 0 < bipartiteMargin a := by
  unfold bipartiteMargin
  positivity

theorem bipartiteMargin_le {a : ℝ} (ha : 0 < a) : bipartiteMargin a ≤ a := by
  unfold bipartiteMargin
  rw [div_le_iff₀ (by positivity)]
  have h1 : a ^ 2 ≤ 2 * (2 + a) ^ 2 + a ^ 3 := by
    have h2 : 0 < a ^ 3 := by positivity
    nlinarith
  calc a ^ 3 = a * a ^ 2 := by ring
    _ ≤ a * (2 * (2 + a) ^ 2 + a ^ 3) := mul_le_mul_of_nonneg_left h1 ha.le

theorem boundedMargin_pos {Δ : ℕ} (hΔ : 0 < Δ) {a : ℝ} (ha : 0 < a) : 0 < boundedMargin Δ a := by
  have h1 : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  unfold boundedMargin
  positivity

theorem boundedMargin_le {Δ : ℕ} (hΔ : 0 < Δ) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    boundedMargin Δ a ≤ a :=
  (closed_le_textMargin ha ha1 hΔ).trans (textMargin_le ha _ _)

/-- The distances of Theorem C(d) for bipartite graphs, by the recursion of Section 6.2. They depend only
on `e`. -/
noncomputable def bipartiteTextDist (e : ℝ) : ℕ → ℕ := stepDist radius bipartiteMargin e

/-- The distances of Theorem C(d) for signed lists with at most `Δ` members, by the recursion of
Section 6.2. They depend only on `e` and `Δ`. -/
noncomputable def boundedTextDist (Δ : ℕ) (e : ℝ) : ℕ → ℕ := stepDist radius (boundedMargin Δ) e

section Labels

variable {V σ : Type*} [TopologicalSpace V]

/-- The recursion of Section 6.2, for any functions `M` and `δ` that serve in Lemma 4.1. -/
theorem separated_sets_text (L : Labels V σ) [T2Space V] [SecondCountableTopology V]
    (hbase : ∀ (x : V) (U : Set V), IsOpen U → x ∈ U → ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ U)
    {M : ℝ → ℕ} {δ : ℝ → ℝ} (hδ : ∀ a, 0 < a → 0 < δ a) (hδa : ∀ a, 0 < a → a ≤ 1 → δ a ≤ a)
    (hloc : ∀ a, 0 < a → ∀ W, IsClopen W → TutteMargin L.graph W a → ∀ x ∈ W,
      ∃ U, IsLocalRemoval L W a x U (M a) (δ a)) {e : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hT : TutteMargin L.graph Set.univ e) {K : ℕ → Set V} (hK : ∀ j, IsClosed (K (j + 1)))
    (hsep : ∀ j, ∀ x ∈ K (j + 1), ∀ y ∈ K (j + 1),
      y ∈ ball L.graph Set.univ {x} (stepDist M δ e (j + 1)) → y = x) :
    ∃ U, IsOpen U ∧ (∀ j, K (j + 1) ⊆ U) ∧ (∃ c, IsClopenMatching L U c) ∧
      ∃ μ, IsMatchingOn L.graph Uᶜ μ := by
  have ha := stepMargin_pos hδ he
  refine separated_sets_labels L hbase (a := stepMargin δ e) (δ := fun j => δ (stepMargin δ e j))
    (M := fun j => M (stepMargin δ e j)) (R := fun j => ⌈6 / δ (stepMargin δ e j)⌉₊)
    (s := stepDist M δ e) hT (fun j => hδ _ (ha j))
    (fun j => hδa _ (ha j) (stepMargin_le hδ hδa he he1 j)) (fun j => le_rfl)
    (fun j W hW hTW x hx => ?_) (fun j => Nat.le_ceil _) (fun j => le_rfl) hK hsep
  obtain ⟨U, hU⟩ := hloc _ (ha j) W hW hTW x hx
  exact ⟨U, hU.clopen, hU.mem, hU.sub, hU.removal⟩

end Labels

section Statements

variable {V ι : Type*} [TopologicalSpace V]

/-- On the empty space the conclusion holds for any distances. -/
theorem empty_case [IsEmpty V] (h : ι → PartialHomeomorph V V) {K : ℕ → Set V} :
    ∃ U, IsOpen U ∧ (∀ j, K (j + 1) ⊆ U) ∧ (∃ P, ClopenMatchingOn h U P) ∧
      ∃ M : ((labelGraph h).induce Uᶜ).Subgraph, M.IsPerfectMatching :=
  ⟨∅, isOpen_empty, fun _ v => isEmptyElim v,
    ⟨fun _ => ∅, fun _ v => isEmptyElim v, fun _ v => isEmptyElim v,
      fun _ => ⟨isClosed_discrete _, isOpen_discrete _⟩, fun v => isEmptyElim v⟩,
    ⟨⊤, fun v => isEmptyElim v.1, fun v => isEmptyElim v.1⟩⟩

/-- **Theorem C(d), bipartite graphs, with the distances of Section 6.2.** The distances come
from the recursion. -/
theorem theoremC_d_bipartite_text [T2Space V] [SecondCountableTopology V]
    (hbase : TopologicalSpace.IsTopologicalBasis {C : Set V | IsClopen C})
    (h : ι → PartialHomeomorph V V) (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h)
    (hbip : (labelGraph h).IsBipartite) {e : ℝ} (he : 0 < e) (hT : T (labelGraph h) e 1)
    (K : ℕ → Set V) (hK : ∀ j, IsClosed (K (j + 1)))
    (hsep : ∀ j, ∀ x ∈ K (j + 1), ∀ y ∈ K (j + 1), x ≠ y →
      (bipartiteTextDist e (j + 1) : ℕ∞) < (labelGraph h).edist x y) :
    ∃ U, IsOpen U ∧ (∀ j, K (j + 1) ⊆ U) ∧ (∃ P, ClopenMatchingOn h U P) ∧
      ∃ M : ((labelGraph h).induce Uᶜ).Subgraph, M.IsPerfectMatching := by
  have hgr := signed_graph h hne hLS
  have hb : ∀ (x : V) (U : Set V), IsOpen U → x ∈ U → ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ U :=
    fun x U hU hx => by
      obtain ⟨C, hC, hxC, hCU⟩ := hbase.exists_subset_of_mem_open hx hU
      exact ⟨C, hC, hxC, hCU⟩
  have hT' : TutteMargin (signed h hne hLS).graph Set.univ e := by
    rw [hgr]
    exact (cutoffMargin_one_iff he.le).1 (T_iff.1 hT)
  rcases isEmpty_or_nonempty V with hV | ⟨⟨x₀⟩⟩
  · exact empty_case h
  obtain ⟨S, hS⟩ := exists_side hbip
  refine statement_of_labels h hne hLS (separated_sets_text (signed h hne hLS) hb
    (M := radius) (δ := bipartiteMargin) (fun a ha => bipartiteMargin_pos ha)
    (fun a ha _ => bipartiteMargin_le ha) (fun a ha W hW hTW x hx => ?_) he
    (hT'.le_one (Set.mem_univ x₀)) hT' hK (fun j x hx y hy hxy => ?_))
  · exact lemma41_bipartite _ hb hW ha hTW (Sd := S)
      (by rw [hgr]; exact fun x _ y _ => hS x y) hx
  · rw [hgr, mem_ball_univ_iff] at hxy
    by_contra hne
    exact absurd hxy (not_le.2 (hsep j x hx y hy fun h => hne h.symm))

/-- **Theorem C(d), bounded lists, with the distances of Section 6.2.** The distances come from
the recursion. -/
theorem theoremC_d_bounded_text [T2Space V] [SecondCountableTopology V]
    (hbase : TopologicalSpace.IsTopologicalBasis {C : Set V | IsClopen C})
    (h : ι → PartialHomeomorph V V) (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h)
    {Δ : ℕ} (hΔ : ∀ v, {s | v ∈ signedDom h s}.encard ≤ Δ) {e : ℝ} (he : 0 < e)
    (hT : T (labelGraph h) e 1) (K : ℕ → Set V) (hK : ∀ j, IsClosed (K (j + 1)))
    (hsep : ∀ j, ∀ x ∈ K (j + 1), ∀ y ∈ K (j + 1), x ≠ y →
      (boundedTextDist Δ e (j + 1) : ℕ∞) < (labelGraph h).edist x y) :
    ∃ U, IsOpen U ∧ (∀ j, K (j + 1) ⊆ U) ∧ (∃ P, ClopenMatchingOn h U P) ∧
      ∃ M : ((labelGraph h).induce Uᶜ).Subgraph, M.IsPerfectMatching := by
  have hgr := signed_graph h hne hLS
  have hb : ∀ (x : V) (U : Set V), IsOpen U → x ∈ U → ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ U :=
    fun x U hU hx => by
      obtain ⟨C, hC, hxC, hCU⟩ := hbase.exists_subset_of_mem_open hx hU
      exact ⟨C, hC, hxC, hCU⟩
  have hT' : TutteMargin (signed h hne hLS).graph Set.univ e := by
    rw [hgr]
    exact (cutoffMargin_one_iff he.le).1 (T_iff.1 hT)
  -- the full lists bound the lists inside any `W`
  have hΔW : ∀ (W : Set V) v, ((signed h hne hLS).signedList W v).ncard ≤ Δ := fun W v => by
    have h1 : (signed h hne hLS).signedList W v ⊆ {s | v ∈ signedDom h s} := fun _ hs => hs.1
    exact (Set.ncard_le_ncard h1 ((signed h hne hLS).finite v)).trans
      (Set.encard_le_coe_iff_finite_ncard_le.1 (hΔ v)).2
  rcases isEmpty_or_nonempty V with hV | ⟨⟨x₀⟩⟩
  · exact empty_case h
  have hΔ0 : 0 < Δ := by
    obtain ⟨m, hm⟩ := exists_matching_of_tutte
      (fun a _ => (signed h hne hLS).locFinite Set.univ a) (hT'.tutte he.le)
    obtain ⟨s, hs, _⟩ := hm.adj x₀ (Set.mem_univ _)
    have h1 : s ∈ (signed h hne hLS).signedList Set.univ x₀ := ⟨hs, Set.mem_univ _⟩
    exact ((Set.ncard_pos ((signed h hne hLS).finite_signedList _ _)).2 ⟨s, h1⟩).trans_le
      (hΔW Set.univ x₀)
  refine statement_of_labels h hne hLS (separated_sets_text (signed h hne hLS) hb
    (M := radius) (δ := boundedMargin Δ) (fun a ha => boundedMargin_pos hΔ0 ha)
    (fun a ha ha1 => boundedMargin_le hΔ0 ha ha1)
    (fun a ha W hW hTW x hx => lemma41_bounded _ hb hW ha hTW (fun v _ => hΔW W v) hx) he
    (hT'.le_one (Set.mem_univ x₀)) hT' hK
    (fun j x hx y hy hxy => ?_))
  rw [hgr, mem_ball_univ_iff] at hxy
  by_contra hne
  exact absurd hxy (not_le.2 (hsep j x hx y hy fun h => hne h.symm))

end Statements

end Paper1
