import Paper1.Lemma33
import Paper1.Lemma41
import Paper1.Presentations

/-!
# Paper 1: Corollary 2.1 and Lemmas 3.1, 3.2 and 3.3 as they are printed

The proofs are in other files, some of them in a more general form. Here each result is one theorem with the
hypotheses of the text. Margins are those of Definition 1.1, and perfect matchings are Mathlib's.
-/

namespace Paper1

open Topology

/-- **Corollary 2.1 (when only the sources need partners).** Let `V` be a countable regular Hausdorff space with
(LS), and let `A` be clopen. Suppose that every edge joins `A` to its complement, and that the strict Hall
inequality holds for the finite subsets of `A`. Then a clopen set that contains `A` has a clopen matching. The
labels may lead in either direction. -/
theorem corollary21 {V ι : Type*} [TopologicalSpace V] [T2Space V] [RegularSpace V] [Countable V] {A : Set V}
    (hA : IsClopen A) (h : ι → PartialHomeomorph V V) (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x)
    (hLS : LS h) (hbip : ∀ x y, (labelGraph h).Adj x y → (x ∈ A ↔ y ∉ A)) {η : ℝ} (hη : 0 < η)
    (hH : StrictHall (labelGraph h) A η) :
    ∃ U, IsClopen U ∧ A ⊆ U ∧ ∃ P, ClopenMatchingOn h U P := by
  obtain ⟨P, hP, hU⟩ := exists_cover_of_side hA h hne hLS hbip hη hH
  have hpiece : ∀ s, IsClopen (piece h P s) := by
    rintro ⟨i, _ | _⟩
    · exact (signed h hne hLS).isClopen_image (i, true) (hP.clopen i) (hP.sub i)
    · exact hP.clopen i
  refine ⟨⋃ s, piece h P s, hU, fun a ha => Set.mem_iUnion.2 (hP.cover a ha), P, hP.sub,
    Set.subset_iUnion _, fun s => (hpiece s).preimage continuous_subtype_val, fun v hv => ?_⟩
  obtain ⟨s, hs⟩ := Set.mem_iUnion.1 hv
  exact ⟨s, hs, fun t ht => hP.unique v t s ht hs⟩

section Section3

variable {V : Type*} {K : SimpleGraph V}

/-- The property `T(e, 1)` of Definition 1.1 on the whole graph, in the form used in the proofs. -/
theorem T_one_iff_univ {e : ℝ} (he : 0 ≤ e) : T K e 1 ↔ TutteMargin K Set.univ e :=
  T_iff.trans (cutoffMargin_one_iff he)

/-- **Lemma 3.1 (Hall and Tutte margins).** In a nonempty locally finite bipartite graph a two-sided Hall margin
`η > 0` gives the Tutte margin `η / (2 + η)`. Conversely, a Tutte margin `e > 0` satisfies `e < 1` and gives the Hall
margin `2 e / (1 - e)`. The side `A` can be an arbitrary set. -/
theorem lemma31 [Nonempty V] (hlf : ∀ v, (K.neighborSet v).Finite) {A : Set V}
    (hbip : ∀ x y, K.Adj x y → (x ∈ A ↔ y ∉ A)) :
    (∀ η : ℝ, 0 < η → HallMargin K A η → T K (η / (2 + η)) 1) ∧
      ∀ e : ℝ, 0 < e → T K e 1 → e < 1 ∧ HallMargin K A (2 * e / (1 - e)) :=
  ⟨fun _ hη hH => (T_one_iff_univ (by positivity)).2 (tutteMargin_of_hallMargin hbip hη.le hH),
    fun _ he hT => hallMargin_of_tutteMargin hbip hlf he ((T_one_iff_univ he.le).1 hT)⟩

/-- The partner function of a perfect matching. -/
theorem exists_partner_function {M : K.Subgraph} (hM : M.IsPerfectMatching) :
    ∃ m, IsMatchingOn K Set.univ m ∧ ∀ v w, M.Adj v w ↔ m v = w := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hM
  choose m hm huniq using hM
  have h1 : ∀ v w, M.Adj v w ↔ m v = w := fun v w =>
    ⟨fun h => (huniq v w h).symm, fun h => h ▸ hm v⟩
  exact ⟨m, ⟨fun _ _ => Set.mem_univ _, fun v _ => (hm v).adj_sub, fun v _ => (h1 _ _).1 (hm v).symm⟩, h1⟩

/-- The perfect matching of a partner function. -/
theorem IsMatchingOn.exists_perfectMatching_univ {m : V → V} (hm : IsMatchingOn K Set.univ m) :
    ∃ M : K.Subgraph, M.IsPerfectMatching :=
  ⟨{ verts := Set.univ
     Adj := fun v w => m v = w
     adj_sub := fun {v _} h => h ▸ hm.adj v (Set.mem_univ v)
     edge_vert := fun _ => Set.mem_univ _
     symm := ⟨fun v _ h => h ▸ hm.invol v (Set.mem_univ v)⟩ },
    SimpleGraph.Subgraph.isPerfectMatching_iff.2 fun v => ⟨m v, rfl, fun _ h => Eq.symm h⟩⟩

/-- **The proof of Lemma 3.2.** The graph may also be empty or uncountable here. In (b) the set `Q` contains the
partners of its members. -/
theorem exists_rays_and_bounded_pairs (hlf : ∀ v, (K.neighborSet v).Finite) {e : ℝ} (he : 0 < e) (hT : T K e 1) :
    (∃ M : K.Subgraph, M.IsPerfectMatching) ∧ ∀ M : K.Subgraph, M.IsPerfectMatching →
      (∀ v, ∃ ρ : ℕ → V, ρ 0 = v ∧ Function.Injective ρ ∧ (∀ n, K.Adj (ρ n) (ρ (n + 1))) ∧
        ∀ j, M.Adj (ρ (2 * j)) (ρ (2 * j + 1))) ∧
      ∀ x, ∃ Q : Finset V, x ∈ Q ∧ (∀ v ∈ Q, ∀ w, M.Adj v w → w ∈ Q) ∧ (Q.card : ℝ) ≤ 2 / e ∧
        T (K.induce (Q : Set V)ᶜ) (e / (1 + Q.card)) 1 := by
  have hT' := (T_one_iff_univ he.le).1 hT
  have hlf' : ∀ a ∈ Set.univ, {b | b ∈ Set.univ ∧ K.Adj a b}.Finite := fun a _ =>
    (hlf a).subset fun _ h => h.2
  constructor
  · obtain ⟨m, hm⟩ := exists_matching_of_tutte hlf' (hT'.tutte he.le)
    exact hm.exists_perfectMatching_univ
  intro M hM
  obtain ⟨m, hm, hMm⟩ := exists_partner_function hM
  refine ⟨fun v => ?_, fun x => ?_⟩
  · obtain ⟨ρ, hρ⟩ := exists_rays he hT' hlf' hm v (Set.mem_univ v)
    exact ⟨ρ, hρ.zero, hρ.inj, hρ.adj, fun j => (hMm _ _).2 (hρ.partner j).symm⟩
  · obtain ⟨Q, hx, _, hQm, hQe, hQT⟩ := exists_bounded_pairs he hT' hm (Set.mem_univ x)
    refine ⟨Q, hx, fun v hv w hvw => (hMm v w).1 hvw ▸ hQm v hv, hQe, ?_⟩
    rw [Set.compl_eq_univ_diff]
    exact (T_induce_iff (by positivity)).2 hQT

/-- In a perfect matching, a set that contains the partners of its members is equal to the set of these
partners. -/
theorem partners_eq_self {M : K.Subgraph} (hM : M.IsPerfectMatching) {Q : Set V}
    (hQ : ∀ v ∈ Q, ∀ w, M.Adj v w → w ∈ Q) : {w | ∃ v ∈ Q, M.Adj v w} = Q := by
  ext w
  constructor
  · rintro ⟨v, hv, h⟩
    exact hQ v hv w h
  · intro hw
    obtain ⟨v, hv, _⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.1 hM w
    exact ⟨v, hQ w hw v hv, hv.symm⟩

/-- **Lemma 3.2 (a bounded set of pairs).** Let `K` be a nonempty countable locally finite graph with the Tutte
margin `e > 0`. It has a perfect matching. For any perfect matching `M` the following hold.

(a) From each vertex there is an infinite path without repeated vertices whose first, third, fifth, ... edges
belong to `M`.

(b) For each `x` there is a finite set `Q` with `x ∈ Q`, `Q* = Q` and `|Q| ≤ 2 / e`, such that `K - Q` has the Tutte
margin `e / (1 + |Q|)`. Here `Q*` is the set of the partners of the members of `Q`. -/
theorem lemma32 [Nonempty V] [Countable V] (hlf : ∀ v, (K.neighborSet v).Finite) {e : ℝ} (he : 0 < e)
    (hT : T K e 1) :
    (∃ M : K.Subgraph, M.IsPerfectMatching) ∧ ∀ M : K.Subgraph, M.IsPerfectMatching →
      (∀ v, ∃ ρ : ℕ → V, ρ 0 = v ∧ Function.Injective ρ ∧ (∀ n, K.Adj (ρ n) (ρ (n + 1))) ∧
        ∀ j, M.Adj (ρ (2 * j)) (ρ (2 * j + 1))) ∧
      ∀ x, ∃ Q : Finset V, x ∈ Q ∧ {w | ∃ v ∈ (Q : Set V), M.Adj v w} = Q ∧ (Q.card : ℝ) ≤ 2 / e ∧
        T (K.induce (Q : Set V)ᶜ) (e / (1 + Q.card)) 1 := by
  obtain ⟨h1, h2⟩ := exists_rays_and_bounded_pairs hlf he hT
  refine ⟨h1, fun M hM => ⟨(h2 M hM).1, fun x => ?_⟩⟩
  obtain ⟨Q, hx, hQ, hQe, hQT⟩ := (h2 M hM).2 x
  exact ⟨Q, hx, partners_eq_self hM hQ, hQe, hQT⟩

/-- **Lemma 3.3 (ears).** Let `K` be a nonempty countable locally finite graph with the Tutte margin `e > 0`, let `M`
be a perfect matching of `K` with the partner function `m`, and let `Q` be a nonempty finite set with `Q* = Q`. Then
there is a list `E` of paths that partition `Q`. Each path has the form `(u₁, …, u_{2l})`, where `u_{2j}` is the
partner of `u_{2j-1}`. Its first and its last vertex have neighbors outside `Q` or in earlier paths of the list. -/
theorem lemma33 [Nonempty V] [Countable V] (hlf : ∀ v, (K.neighborSet v).Finite) {e : ℝ} (he : 0 < e)
    (hT : T K e 1) {M : K.Subgraph} (hM : M.IsPerfectMatching) {Q : Finset V} (_hne : Q.Nonempty)
    (hQ : {w | ∃ v ∈ (Q : Set V), M.Adj v w} = Q) :
    ∃ m : V → V, (∀ v w, M.Adj v w ↔ m v = w) ∧ ∃ E, IsEarDecomposition K m Q E := by
  obtain ⟨m, hm, hMm⟩ := exists_partner_function hM
  refine ⟨m, hMm, exists_earDecomposition hlf he ((T_one_iff_univ he.le).1 hT) hm fun q hq => ?_⟩
  have h1 : m q ∈ (Q : Set V) := hQ ▸ ⟨q, hq, (hMm _ _).2 rfl⟩
  exact h1

end Section3

end Paper1
