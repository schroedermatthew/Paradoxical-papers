import Paper1.PaperConstants
import Paper1.TheoremCb

/-!
# Paper 1: the recursion for Theorem C(d) (Section 6.2)

`closed_step` is one step, and `separated_sets_labels` is the recursion for any numbers that serve in Lemma
4.1. `PaperDistances` inserts the numbers of the text, and `TheoremCd` states the theorem with the formulas
for the distances.
-/

namespace Paper1

open Topology

section Labels

variable {V σ : Type*} [TopologicalSpace V]

/-- **Lemma 4.1 with one radius `M` and one margin `δ` for all points** of the remainder `W`. -/
def UniformRemoval (L : Labels V σ) (W : Set V) (M : ℕ) (δ : ℝ) : Prop :=
  ∀ x ∈ W, ∃ U, IsClopen U ∧ x ∈ U ∧ U ⊆ W ∧
    ∀ P, IsClopen P → P ⊆ U → ∃ Z, IsClopen Z ∧ P ⊆ Z ∧ Z ⊆ ball L.graph W P M ∧
      (∃ c, IsClopenMatching L Z c ∧ (c '' Z).Finite) ∧ TutteMargin L.graph (W \ Z) δ

/-- **One step of Section 6.2.** One radius `M` and one margin `δ` serve at all points of `W`. Then a
closed set whose points are farther apart than `2 M + 2 R + 2`, with `R ≥ 6 / δ`, lies in a clopen
matched set whose removal leaves the margin `δ / 2`. -/
theorem closed_step (L : Labels V σ) [SecondCountableTopology V] [Nonempty σ]
    (hbase : ∀ (x : V) (U : Set V), IsOpen U → x ∈ U → ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ U)
    {W : Set V} (hW : IsClopen W) {M : ℕ} {e δ : ℝ} (hδ : 0 < δ) (hδe : δ ≤ e)
    (hT : TutteMargin L.graph W e) (hloc : UniformRemoval L W M δ) {R s : ℕ} (hR : 6 / δ ≤ R)
    (hs : 2 * M + 2 * R + 2 ≤ s) {K : Set V} (hK : IsClosed K) (hKW : K ⊆ W)
    (hsep : ∀ x ∈ K, ∀ y ∈ K, y ∈ ball L.graph W {x} s → y = x) :
    ∃ (Z : Set V) (c : V → σ), IsClopen Z ∧ Z ⊆ W ∧ K ⊆ Z ∧ IsClopenMatching L Z c ∧
      TutteMargin L.graph (W \ Z) (δ / 2) := by
  classical
  have hloc' : ∀ x, ∃ U, x ∈ W → IsClopen U ∧ x ∈ U ∧ U ⊆ W ∧
      ∀ P, IsClopen P → P ⊆ U → ∃ Z, IsClopen Z ∧ P ⊆ Z ∧ Z ⊆ ball L.graph W P M ∧
        (∃ c, IsClopenMatching L Z c ∧ (c '' Z).Finite) ∧ TutteMargin L.graph (W \ Z) δ := by
    intro x
    by_cases hx : x ∈ W
    · obtain ⟨U, hU⟩ := hloc x hx
      exact ⟨U, fun _ => hU⟩
    · exact ⟨∅, fun h => absurd h hx⟩
  choose O hO using hloc'
  -- separated neighborhoods of the points of `K`
  obtain ⟨P, hP, hKP, hPO, hPsep, hPfin⟩ := lemma61 L hbase hW hK hKW hsep O fun x hx =>
    (hO x (hKW hx)).1.2.mem_nhds (hO x (hKW hx)).2.1
  -- their matched sets
  have hZ : ∀ i, ∃ (Z : Set V) (c : V → σ), IsClopen Z ∧ P i ⊆ Z ∧
      Z ⊆ ball L.graph W (P i) M ∧ Z ⊆ W ∧ IsClopenMatching L Z c ∧
      TutteMargin L.graph (W \ Z) δ := by
    intro i
    rcases hPO i with h | ⟨x, hx, hPx⟩
    · refine ⟨∅, fun _ => Classical.arbitrary σ, isClopen_empty, h.subset, Set.empty_subset _,
        Set.empty_subset _, isClopenMatching_empty _ _, ?_⟩
      rw [Set.diff_empty]
      exact hT.mono hδe
    · obtain ⟨_, _, h1, h2⟩ := hO x (hKW hx)
      obtain ⟨Z, hZ, hPZ, hZb, ⟨c, hc, _⟩, hTZ⟩ := h2 (P i) (hP i) hPx
      exact ⟨Z, c, hZ, hPZ, hZb, hZb.trans (ball_subset (hPx.trans h1) _), hc, hTZ⟩
  choose Z c hZc hPZ hZb hZW hcm hTZ using hZ
  -- their union is clopen, by local finiteness
  have hclopen : IsClopen (⋃ i, Z i) := isClopen_iUnion_of_locallyFinite hW (hPfin M) hZc hZb hZW
  -- they are far apart
  have hfar : ∀ i j, i ≠ j → ∀ a ∈ Z i, ∀ b ∈ Z j, b ∉ ball L.graph W {a} (2 * R + 2) := by
    intro i j hij a ha b hb hab
    obtain ⟨p, hp, hpa⟩ := mem_ball_iff.1 (hZb i ha)
    obtain ⟨q, hq, hqb⟩ := mem_ball_iff.1 (hZb j hb)
    have h2 := ball_add (ball_add hpa hab) (ball_symm (hZW j (hPZ j hq)) hqb)
    exact hPsep i j hij p hp q hq (ball_mono (by omega) h2)
  obtain ⟨c', hc'⟩ := exists_matching_iUnion hcm fun v i j hi hj => by
    by_contra hij
    exact hfar i j hij v hi v hj (mem_ball_self _ _)
  exact ⟨⋃ i, Z i, c', hclopen, Set.iUnion_subset hZW, hKP.trans (Set.iUnion_mono hPZ), hc',
    separated_removals hZW hδ (hT.mono hδe) hTZ hR hfar⟩

/-- **The recursion of Section 6.2**, for signed labels. The numbers are fixed in advance: the margin
`a j` before the step for `K (j + 1)`, and the radius `M j` and the margin `δ j` that Lemma 4.1 gives
for it. -/
theorem separated_sets_labels (L : Labels V σ) [T2Space V] [SecondCountableTopology V]
    (hbase : ∀ (x : V) (U : Set V), IsOpen U → x ∈ U → ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ U)
    {a δ : ℕ → ℝ} {M R s : ℕ → ℕ} (hT : TutteMargin L.graph Set.univ (a 0))
    (hδ : ∀ j, 0 < δ j) (hδa : ∀ j, δ j ≤ a j) (ha : ∀ j, a (j + 1) ≤ δ j / 2)
    (hloc : ∀ j W, IsClopen W → TutteMargin L.graph W (a j) → UniformRemoval L W (M j) (δ j))
    (hR : ∀ j, 6 / δ j ≤ R j) (hs : ∀ j, 2 * M j + 2 * R j + 2 ≤ s (j + 1)) {K : ℕ → Set V}
    (hK : ∀ j, IsClosed (K (j + 1)))
    (hsep : ∀ j, ∀ x ∈ K (j + 1), ∀ y ∈ K (j + 1),
      y ∈ ball L.graph Set.univ {x} (s (j + 1)) → y = x) :
    ∃ U, IsOpen U ∧ (∀ j, K (j + 1) ⊆ U) ∧ (∃ c, IsClopenMatching L U c) ∧
      ∃ μ, IsMatchingOn L.graph Uᶜ μ := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨∅, isOpen_empty, fun j v => (hV.false v).elim,
      ⟨fun v => (hV.false v).elim, fun v => (hV.false v).elim, fun v => (hV.false v).elim,
        fun v => (hV.false v).elim, fun v => (hV.false v).elim⟩,
      ⟨id, fun v => (hV.false v).elim, fun v => (hV.false v).elim, fun v => (hV.false v).elim⟩⟩
  have ha0 : ∀ j, 0 < a j := fun j => (hδ j).trans_le (hδa j)
  haveI : Nonempty σ := nonempty_labels _ (hT.tutte (ha0 0).le)
  have step : ∀ (j : ℕ) (W : Set V), ∃ (Z : Set V) (c : V → σ),
      IsClopen W ∧ TutteMargin L.graph W (a j) →
      Z ⊆ W ∧ K (j + 1) ∩ W ⊆ Z ∧ IsClopenMatching L Z c ∧ IsClopen (W \ Z) ∧
        TutteMargin L.graph (W \ Z) (a (j + 1)) := by
    intro j W
    by_cases h : IsClopen W ∧ TutteMargin L.graph W (a j)
    · obtain ⟨hW, hTW⟩ := h
      obtain ⟨Z, c, hZ, hZW, hKZ, hc, hTZ⟩ := closed_step L hbase hW (hδ j) (hδa j) hTW
        (hloc j W hW hTW) (hR j) (hs j) ((hK j).inter hW.1) Set.inter_subset_right
        fun x hx y hy hxy => hsep j x hx.1 y hy.1 (ball_mono_left (Set.subset_univ W) _ hxy)
      exact ⟨Z, c, fun _ => ⟨hZW, hKZ, hc, hW.diff hZ, hTZ.mono (ha j)⟩⟩
    · exact ⟨∅, fun _ => Classical.arbitrary σ, fun h' => absurd h' h⟩
  choose Z c hstep using step
  let W : ℕ → Set V := fun n => Nat.rec Set.univ (fun j W => W \ Z j W) n
  have hWs : ∀ n, W (n + 1) = W n \ Z n (W n) := fun n => rfl
  have hW : ∀ n, IsClopen (W n) ∧ TutteMargin L.graph (W n) (a n) := by
    intro n
    induction n with
    | zero => exact ⟨isClopen_univ, hT⟩
    | succ n ih =>
      rw [hWs]
      exact (hstep n (W n) ih).2.2.2
  obtain ⟨hU, hc, hTU⟩ := exists_limit L (W := W) (Z := fun n => Z n (W n))
    (c := fun n => c n (W n)) rfl hWs (fun n => (hstep n _ (hW n)).1)
    (fun n => (hstep n _ (hW n)).2.2.1) fun n => (hW n).2.tutte (ha0 n).le
  refine ⟨⋃ n, Z n (W n), hU, fun j v hv => ?_, hc,
    exists_matching_of_tutte (fun a _ => L.locFinite _ a) hTU⟩
  -- a point of `K (j + 1)` was matched before stage `j`, or it is matched at that stage
  by_contra hvU
  have hvW : ∀ n, v ∈ W n := by
    intro n
    induction n with
    | zero => exact Set.mem_univ v
    | succ n ih =>
      rw [hWs]
      exact ⟨ih, fun h => hvU (Set.mem_iUnion.2 ⟨n, h⟩)⟩
  exact hvU (Set.mem_iUnion.2 ⟨j, (hstep j _ (hW j)).2.1 ⟨hv, hvW j⟩⟩)

end Labels

section Statements

variable {V ι : Type*} [TopologicalSpace V]

/-- A side of a bipartite graph. No topology is involved. -/
theorem exists_side {V : Type*} {G : SimpleGraph V} (h : G.IsBipartite) :
    ∃ S : Set V, ∀ x y, G.Adj x y → (x ∈ S ↔ y ∉ S) := by
  obtain ⟨C⟩ := h
  refine ⟨{v | C v = 0}, fun x y hxy => ?_⟩
  have h1 : C x ≠ C y := C.valid hxy
  change C x = 0 ↔ ¬C y = 0
  generalize C x = a at *
  generalize C y = b at *
  revert a b
  decide

/-- From signed labels back to the paper's notion of a clopen matching on `U`. -/
theorem statement_of_labels (h : ι → PartialHomeomorph V V)
    (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h) {K : ℕ → Set V}
    (H : ∃ U, IsOpen U ∧ (∀ j, K (j + 1) ⊆ U) ∧
      (∃ c, IsClopenMatching (signed h hne hLS) U c) ∧
      ∃ μ, IsMatchingOn (signed h hne hLS).graph Uᶜ μ) :
    ∃ U, IsOpen U ∧ (∀ j, K (j + 1) ⊆ U) ∧ (∃ P, ClopenMatchingOn h U P) ∧
      ∃ M : ((labelGraph h).induce Uᶜ).Subgraph, M.IsPerfectMatching := by
  obtain ⟨U, hU, hKU, ⟨c, hc⟩, μ, hμ⟩ := H
  rw [signed_graph] at hμ
  exact ⟨U, hU, hKU, ⟨_, clopenMatchingOn_of_labels h hne hLS hc⟩, exists_perfectMatching hμ⟩

end Statements

end Paper1
