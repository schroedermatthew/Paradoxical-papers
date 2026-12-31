import Paper1.Compact
import Paper1.Limit
import Paper1.TheoremC
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.ExtremallyDisconnected

/-!
# Paper 1: Theorem C(b), compact sets and ideals (Section 5.3)

`theoremC_b` is the paper's statement. The remarks after its proof are `theoremC_b_everywhere`,
`theoremC_b_baire` and `theoremC_b_extremallyDisconnected`.
-/

namespace Paper1

open Topology

/-! ### Ideals and transversals -/

/-- **A σ-ideal** of subsets of `V` (Section 2.2): it contains the empty set and is closed under
taking subsets and countable unions. -/
structure IsSigmaIdeal {V : Type*} (𝓘 : Set (Set V)) : Prop where
  empty : ∅ ∈ 𝓘
  subset : ∀ {A B : Set V}, A ⊆ B → B ∈ 𝓘 → A ∈ 𝓘
  iUnion : ∀ A : ℕ → Set V, (∀ n, A n ∈ 𝓘) → ⋃ n, A n ∈ 𝓘

theorem IsSigmaIdeal.biUnion {V : Type*} {𝓘 : Set (Set V)} (h : IsSigmaIdeal 𝓘) {κ : Type*}
    {t : Set κ} (ht : t.Countable) {A : κ → Set V} (hA : ∀ i ∈ t, A i ∈ 𝓘) :
    ⋃ i ∈ t, A i ∈ 𝓘 := by
  rcases t.eq_empty_or_nonempty with rfl | hne
  · simpa using h.empty
  · obtain ⟨f, rfl⟩ := ht.exists_eq_range hne
    rw [Set.biUnion_range]
    exact h.iUnion _ fun n => hA _ (Set.mem_range_self n)

theorem IsSigmaIdeal.union {V : Type*} {𝓘 : Set (Set V)} (h : IsSigmaIdeal 𝓘) {A B : Set V}
    (hA : A ∈ 𝓘) (hB : B ∈ 𝓘) : A ∪ B ∈ 𝓘 := by
  have h1 : ⋃ b ∈ (Set.univ : Set Bool), (if b = true then A else B) ∈ 𝓘 :=
    h.biUnion (Set.to_countable _) fun b _ => by
      split_ifs
      exacts [hA, hB]
  refine h.subset ?_ h1
  rintro x (hx | hx)
  · exact Set.mem_iUnion₂.2 ⟨true, Set.mem_univ _, by simpa using hx⟩
  · exact Set.mem_iUnion₂.2 ⟨false, Set.mem_univ _, by simpa using hx⟩

/-- **A partial transversal** meets each component at most once (Section 2.2). -/
def IsPartialTransversal {V : Type*} (G : SimpleGraph V) (K : Set V) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, G.Reachable x y → x = y

theorem reachable_of_mem_ball {V : Type*} {G : SimpleGraph V} {W : Set V} {x : V} :
    ∀ {r : ℕ} {y : V}, y ∈ ball G W {x} r → G.Reachable x y := by
  intro r
  induction r with
  | zero =>
    intro y hy
    have hy : y = x := hy
    rw [hy]
  | succ r ih =>
    rintro y (hy | ⟨_, z, hz, hzy⟩)
    · exact ih hy
    · exact (ih hz).trans hzy.reachable

section Labels

variable {V σ : Type*} [TopologicalSpace V]

/-! ### The countable sequence of requests -/

/-- **The countable sequence of requests** (Section 5.3). A request is a property of the matched set
that persists when the set grows. Suppose each of countably many requests can be met inside every
clopen remainder with a positive margin, leaving a positive margin. Then one open set with a clopen
matching meets all of them, and the graph outside it has an ordinary perfect matching. -/
theorem exists_open_of_requests (L : Labels V σ) [Nonempty σ] {e : ℝ} (he : 0 < e)
    (hT : TutteMargin L.graph Set.univ e) {ρ : Type*} [Countable ρ] {P : ρ → Set V → Prop}
    (hmono : ∀ r A B, A ⊆ B → P r A → P r B)
    (hstep : ∀ r (W : Set V) (e : ℝ), IsClopen W → 0 < e → TutteMargin L.graph W e →
      ∃ (Z : Set V) (c : V → σ) (δ : ℝ), IsClopen Z ∧ Z ⊆ W ∧ IsClopenMatching L Z c ∧
        0 < δ ∧ TutteMargin L.graph (W \ Z) δ ∧ P r (W \ Z)ᶜ) :
    ∃ U, IsOpen U ∧ (∀ r, P r U) ∧ (∃ c, IsClopenMatching L U c) ∧
      ∃ μ, IsMatchingOn L.graph Uᶜ μ := by
  classical
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · obtain ⟨μ, hμ⟩ := exists_matching_of_tutte (fun a _ => L.locFinite Set.univ a) (hT.tutte he.le)
    refine ⟨∅, isOpen_empty, fun r => (hρ.false r).elim,
      ⟨fun _ => Classical.arbitrary σ, isClopenMatching_empty L _⟩, μ, ?_⟩
    rw [Set.compl_empty]
    exact hμ
  obtain ⟨f, hf⟩ := exists_surjective_nat ρ
  -- a stage: a clopen set of remaining vertices with a positive margin
  let Stage := {W : Set V // IsClopen W ∧ ∃ e : ℝ, 0 < e ∧ TutteMargin L.graph W e}
  have step : ∀ (r : ρ) (s : Stage), ∃ (Z : Set V) (c : V → σ) (s' : Stage),
      Z ⊆ s.1 ∧ IsClopenMatching L Z c ∧ s'.1 = s.1 \ Z ∧ P r (s'.1)ᶜ := by
    rintro r ⟨W, hW, e, he, hT⟩
    obtain ⟨Z, c, δ, hZ, hZW, hc, hδ, hTZ, hP⟩ := hstep r W e hW he hT
    exact ⟨Z, c, ⟨W \ Z, hW.diff hZ, δ, hδ, hTZ⟩, hZW, hc, rfl, hP⟩
  choose Z c nxt hZW hc hnxt hP using step
  let st : ℕ → Stage := fun n =>
    Nat.rec ⟨Set.univ, isClopen_univ, e, he, hT⟩ (fun n s => nxt (f n) s) n
  have hst : ∀ n, (st (n + 1)).1 = (st n).1 \ Z (f n) (st n) := fun n => hnxt (f n) (st n)
  obtain ⟨hU, hc', hTU⟩ := exists_limit L (W := fun n => (st n).1) (Z := fun n => Z (f n) (st n))
    (c := fun n => c (f n) (st n)) rfl hst (fun n => hZW _ _) (fun n => hc _ _) (fun n => by
      obtain ⟨_, e, he, hT⟩ := (st n).2
      exact hT.tutte he.le)
  refine ⟨_, hU, fun r => ?_, hc', exists_matching_of_tutte (fun a _ => L.locFinite _ a) hTU⟩
  obtain ⟨n, rfl⟩ := hf r
  -- what was matched up to stage `n + 1` lies in the union
  refine hmono _ _ _ (fun v hv => ?_) (hP (f n) (st n))
  by_contra hvU
  have h : ∀ k, v ∈ (st k).1 := by
    intro k
    induction k with
    | zero => exact Set.mem_univ v
    | succ k ih =>
      rw [hst]
      exact ⟨ih, fun h => hvU (Set.mem_iUnion.2 ⟨k, h⟩)⟩
  exact hv (h (n + 1))

/-- **The step for an ideal** (Section 5.3). If the matched set is still in the ideal, then one of
the matched neighborhoods of Lemma 4.1 inside the remainder is not. -/
theorem ideal_step (L : Labels V σ) [T2Space V] [Nonempty σ]
    (hbase : ∀ (x : V) (U : Set V), IsOpen U → x ∈ U → ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ U)
    {W : Set V} (hW : IsClopen W) {e : ℝ} (he : 0 < e) (hT : TutteMargin L.graph W e)
    {𝓘 : Set (Set V)} (h𝓘 : IsSigmaIdeal 𝓘) {Λ : Set V} (hΛ : IsLindelof Λ) (hΛI : Λ ∉ 𝓘) :
    ∃ (Z : Set V) (c : V → σ) (δ : ℝ), IsClopen Z ∧ Z ⊆ W ∧ IsClopenMatching L Z c ∧
      0 < δ ∧ TutteMargin L.graph (W \ Z) δ ∧ (W \ Z)ᶜ ∉ 𝓘 := by
  by_cases hA : Wᶜ ∈ 𝓘
  · have h1 : Λ ∩ W ∉ 𝓘 := fun h => hΛI (h𝓘.subset (fun x hx => by
      by_cases hxW : x ∈ W
      · exact Or.inr ⟨hx, hxW⟩
      · exact Or.inl hxW) (h𝓘.union hA h))
    have h2 : ∀ x : V, ∃ (Z : Set V) (c : V → σ) (δ : ℝ), x ∈ Λ ∩ W →
        IsClopen Z ∧ x ∈ Z ∧ Z ⊆ W ∧ IsClopenMatching L Z c ∧ 0 < δ ∧
          TutteMargin L.graph (W \ Z) δ := by
      intro x
      by_cases hx : x ∈ Λ ∩ W
      · obtain ⟨U, hU, hxU, hUW, M, δ, hδ, _, h⟩ := local_removal L hbase hW he hT hx.2
        obtain ⟨Z, hZ, hUZ, hZb, ⟨c, hc, _⟩, hTZ⟩ := h U hU Set.Subset.rfl
        exact ⟨Z, c, δ, fun _ => ⟨hZ, hUZ hxU, hZb.trans (ball_subset hUW _), hc, hδ, hTZ⟩⟩
      · exact ⟨∅, fun _ => Classical.arbitrary σ, 0, fun h => absurd h hx⟩
    choose Z c δ hZ using h2
    obtain ⟨t, htc, ht, hcov⟩ := (hΛ.inter_right hW.1).elim_nhds_subcover Z fun x hx =>
      (hZ x hx).1.2.mem_nhds (hZ x hx).2.1
    obtain ⟨x, hx, hxI⟩ : ∃ x ∈ t, Z x ∉ 𝓘 := by
      by_contra hcon
      exact h1 (h𝓘.subset hcov (h𝓘.biUnion htc fun x hx => by_contra fun h => hcon ⟨x, hx, h⟩))
    obtain ⟨h3, _, h4, h5, h6, h7⟩ := hZ x (ht x hx)
    have h8 : Z x ⊆ (W \ Z x)ᶜ := fun v hv h => h.2 hv
    exact ⟨Z x, c x, δ x, h3, h4, h5, h6, h7, fun h => hxI (h𝓘.subset h8 h)⟩
  · refine ⟨∅, fun _ => Classical.arbitrary σ, e, isClopen_empty, Set.empty_subset _,
      isClopenMatching_empty L _, he, ?_, ?_⟩
    · rwa [Set.diff_empty]
    · rwa [Set.diff_empty]

/-- A graph with a perfect matching and at least one vertex has a label. -/
theorem nonempty_labels (L : Labels V σ) [Nonempty V] (hT : Tutte L.graph Set.univ) :
    Nonempty σ := by
  obtain ⟨μ, hμ⟩ := exists_matching_of_tutte (fun a _ => L.locFinite Set.univ a) hT
  obtain ⟨l, _⟩ := hμ.adj (Classical.arbitrary V) (Set.mem_univ _)
  exact ⟨l⟩

/-- **Theorem C(b)** for signed labels. -/
theorem compact_ideals_labels (L : Labels V σ) [T2Space V]
    (hbase : ∀ (x : V) (U : Set V), IsOpen U → x ∈ U → ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ U)
    {e : ℝ} (he : 0 < e) (hT : TutteMargin L.graph Set.univ e) {κ κ' : Type*} [Countable κ]
    [Countable κ'] {K : κ → Set V} (hK : ∀ j, IsCompact (K j))
    (hKt : ∀ j, IsPartialTransversal L.graph (K j)) {𝓘 : κ' → Set (Set V)}
    (h𝓘 : ∀ j, IsSigmaIdeal (𝓘 j)) {Λ : κ' → Set V} (hΛ : ∀ j, IsLindelof (Λ j))
    (hΛI : ∀ j, Λ j ∉ 𝓘 j) :
    ∃ U, IsOpen U ∧ (∀ j, K j ⊆ U) ∧ (∀ j, U ∉ 𝓘 j) ∧ (∃ c, IsClopenMatching L U c) ∧
      ∃ μ, IsMatchingOn L.graph Uᶜ μ := by
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨∅, isOpen_empty, fun j v => (hV.false v).elim, fun j h => ?_,
      ⟨fun v => (hV.false v).elim, fun v => (hV.false v).elim, fun v => (hV.false v).elim,
        fun v => (hV.false v).elim, fun v => (hV.false v).elim⟩,
      id, fun v => (hV.false v).elim, fun v => (hV.false v).elim, fun v => (hV.false v).elim⟩
    have h1 := hΛI j
    rw [Set.eq_empty_of_isEmpty (Λ j)] at h1
    exact h1 h
  haveI := nonempty_labels L (hT.tutte he.le)
  let P : κ ⊕ κ' → Set V → Prop := fun r A =>
    Sum.elim (fun j => K j ⊆ A) (fun j => A ∉ 𝓘 j) r
  have hmono : ∀ r A B, A ⊆ B → P r A → P r B := by
    rintro (j | j) A B hAB h
    · exact Set.Subset.trans h hAB
    · exact fun hB => h ((h𝓘 j).subset hAB hB)
  obtain ⟨U, hU, hP, hc, hμ⟩ := exists_open_of_requests L he hT hmono (by
    rintro (j | j) W e hW he hT
    · obtain ⟨Z, c, δ, hZ, hZW, hKZ, hc, hδ, hTZ⟩ := compact_step L hbase hW he hT
        ((hK j).inter_right hW.1) Set.inter_subset_right
        fun x hx y hy r hxy => (hKt j x hx.1 y hy.1 (reachable_of_mem_ball hxy)).symm
      exact ⟨Z, c, δ, hZ, hZW, hc, hδ, hTZ, fun v hv h => h.2 (hKZ ⟨hv, h.1⟩)⟩
    · exact ideal_step L hbase hW he hT (h𝓘 j) (hΛ j) (hΛI j))
  exact ⟨U, hU, fun j => hP (Sum.inl j), fun j => hP (Sum.inr j), hc, hμ⟩

/-! ### Where can continuity fail? -/

/-- **Extremally disconnected spaces** (end of Section 5.3). A clopen matching on a dense open set
extends to the whole space by taking the closures of its classes. -/
theorem exists_everywhere_of_dense (L : Labels V σ) [ExtremallyDisconnected V] {U : Set V}
    (hU : Dense U) {c : V → σ} (hc : IsClopenMatching L U c) :
    ∃ c', IsClopenMatching L Set.univ c' := by
  classical
  let A : σ → Set V := fun s => {v | v ∈ U ∧ c v = s}
  have hA : ∀ s, IsOpen (A s) := fun s => isOpen_iff_mem_nhds.2 fun v hv => by
    filter_upwards [hc.loc v hv.1] with u hu
    exact ⟨hu.1, hu.2.trans hv.2⟩
  have hB : ∀ s, IsOpen (closure (A s)) := fun s =>
    ExtremallyDisconnected.open_closure _ (hA s)
  have hBdom : ∀ s, closure (A s) ⊆ L.dom s := fun s =>
    closure_minimal (fun v hv => by
      have h := hc.dom v hv.1
      rw [hv.2] at h
      exact h) (L.isClopen_dom s).1
  -- the closures of different classes are disjoint
  have hBd : ∀ s t v, v ∈ closure (A s) → v ∈ closure (A t) → s = t := by
    intro s t v hs ht
    by_contra hst
    have h1 : Disjoint (A s) (A t) := Set.disjoint_left.2 fun u hu hu' =>
      hst (hu.2.symm.trans hu'.2)
    have h2 : Disjoint (closure (A s)) (closure (A t)) :=
      (h1.closure_left (hA t)).closure_right (hB s)
    exact Set.disjoint_left.1 h2 hs ht
  -- they cover the space, because near a point only finitely many labels are present
  have hBcov : ∀ v, ∃ s, v ∈ closure (A s) := by
    intro v
    have h1 : v ∈ closure (⋃ s ∈ {s | v ∈ L.dom s}, A s) := by
      rw [mem_closure_iff_nhds]
      intro N hN
      obtain ⟨u, hu, huU⟩ := mem_closure_iff_nhds.1 (hU v) _
        (Filter.inter_mem hN (L.locConst v))
      exact ⟨u, hu.1, Set.mem_iUnion₂.2 ⟨c u, (hu.2 _).1 (hc.dom u huU), huU, rfl⟩⟩
    rw [(L.finite v).closure_biUnion] at h1
    obtain ⟨s, _, hs⟩ := Set.mem_iUnion₂.1 h1
    exact ⟨s, hs⟩
  choose c' hc' using hBcov
  have huniq : ∀ v s, v ∈ closure (A s) → c' v = s := fun v s hs => hBd _ _ v (hc' v) hs
  refine ⟨c', fun v _ => hBdom _ (hc' v), fun _ _ => Set.mem_univ _, fun v _ => ?_, fun v _ => ?_⟩
  · -- the map takes a class into its inverse class, and so the closure into the closure
    refine huniq _ _ ?_
    have h1 : Set.MapsTo (L.act (c' v)) (A (c' v)) (A (L.inv (c' v))) := by
      intro u hu
      have h2 := hc.mem u hu.1
      have h3 := hc.inv u hu.1
      rw [hu.2] at h2 h3
      exact ⟨h2, h3⟩
    exact (L.continuousAt (hBdom _ (hc' v))).continuousWithinAt.mem_closure (hc' v) h1
  · filter_upwards [(hB (c' v)).mem_nhds (hc' v)] with u hu
    exact ⟨Set.mem_univ _, huniq u _ hu⟩

/-- **Ordinary completion** (Section 5.3). A clopen matching on `U` and an ordinary matching outside
`U` give signed choices everywhere, and each class agrees on `U` with an open set. -/
theorem exists_completion (L : Labels V σ) [Nonempty σ] {U : Set V} {c : V → σ}
    (hc : IsClopenMatching L U c) {μ : V → V} (hμ : IsMatchingOn L.graph Uᶜ μ) :
    ∃ c' : V → σ, (∀ v, v ∈ L.dom (c' v)) ∧ (∀ v, c' (L.act (c' v) v) = L.inv (c' v)) ∧
      ∀ s, ∃ O, IsOpen O ∧ symmDiff {v | c' v = s} O ⊆ Uᶜ := by
  classical
  obtain ⟨lab, hlab⟩ := L.exists_lab
  let c' : V → σ := fun v => if v ∈ U then c v else lab v (μ v)
  have h1 : ∀ v ∈ U, c' v = c v := fun v hv => if_pos hv
  have h2 : ∀ v, v ∉ U → c' v = lab v (μ v) := fun v hv => if_neg hv
  refine ⟨c', fun v => ?_, fun v => ?_, fun s => ⟨{v | v ∈ U ∧ c v = s}, ?_, ?_⟩⟩
  · by_cases hv : v ∈ U
    · rw [h1 v hv]
      exact hc.dom v hv
    · rw [h2 v hv]
      exact (hlab _ _ (hμ.adj v hv)).1
  · by_cases hv : v ∈ U
    · rw [h1 v hv, h1 _ (hc.mem v hv)]
      exact hc.inv v hv
    · obtain ⟨_, h3, h4⟩ := hlab _ _ (hμ.adj v hv)
      rw [h2 v hv, h3, h2 _ (hμ.mem v hv), hμ.invol v hv]
      exact h4
  · refine isOpen_iff_mem_nhds.2 fun v hv => ?_
    filter_upwards [hc.loc v hv.1] with u hu
    exact ⟨hu.1, hu.2.trans hv.2⟩
  · rintro v (⟨h3, h4⟩ | ⟨h3, h4⟩) hv
    · exact h4 ⟨hv, by rw [← h1 v hv]; exact h3⟩
    · exact h4 (by change c' v = s; rw [h1 v hv]; exact h3.2)

end Labels

section Statements

variable {V ι : Type*} [TopologicalSpace V]

theorem isLindelof_of_lindelofSpace {Λ : Set V} (h : LindelofSpace Λ) : IsLindelof Λ := by
  have h1 := (isLindelof_univ (X := Λ)).image continuous_subtype_val
  rwa [Set.image_univ, Subtype.range_coe] at h1

/-- **Theorem C(b) (compact sets and ideals).** `V` is a Hausdorff space with a clopen base, the
labels satisfy (LS), and the graph has a positive Tutte margin. The sets `K j` are countably many
compact partial transversals. The `𝓘 j` are countably many σ-ideals, each with a Lindelöf subspace
`Λ j` outside `𝓘 j`. Then an open set `U` with a clopen matching contains all the `K j` and lies
outside all the `𝓘 j`, and the graph on the complement of `U` has an ordinary perfect matching. -/
theorem theoremC_b [T2Space V]
    (hbase : TopologicalSpace.IsTopologicalBasis {C : Set V | IsClopen C})
    (h : ι → PartialHomeomorph V V) (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h)
    {e : ℝ} (he : 0 < e) (hT : T (labelGraph h) e 1) {κ κ' : Type*} [Countable κ] [Countable κ']
    (K : κ → Set V) (hK : ∀ j, IsCompact (K j))
    (hKt : ∀ j, IsPartialTransversal (labelGraph h) (K j)) (𝓘 : κ' → Set (Set V))
    (h𝓘 : ∀ j, IsSigmaIdeal (𝓘 j)) (Λ : κ' → Set V) (hΛ : ∀ j, LindelofSpace (Λ j))
    (hΛI : ∀ j, Λ j ∉ 𝓘 j) :
    ∃ U, IsOpen U ∧ (∀ j, K j ⊆ U) ∧ (∀ j, U ∉ 𝓘 j) ∧ (∃ P, ClopenMatchingOn h U P) ∧
      ∃ M : ((labelGraph h).induce Uᶜ).Subgraph, M.IsPerfectMatching := by
  have hgr := signed_graph h hne hLS
  obtain ⟨U, hU, hKU, hUI, ⟨c, hc⟩, μ, hμ⟩ := compact_ideals_labels (signed h hne hLS)
    (fun x U hU hx => by
      obtain ⟨C, hC, hxC, hCU⟩ := hbase.exists_subset_of_mem_open hx hU
      exact ⟨C, hC, hxC, hCU⟩) he
    (by rw [hgr]; exact (cutoffMargin_one_iff he.le).1 (T_iff.1 hT)) hK
    (by rw [hgr]; exact hKt) h𝓘 (fun j => isLindelof_of_lindelofSpace (hΛ j)) hΛI
  rw [hgr] at hμ
  exact ⟨U, hU, hKU, hUI, ⟨_, clopenMatchingOn_of_labels h hne hLS hc⟩, exists_perfectMatching hμ⟩

/-- A clopen matching on the whole space, with the pieces clopen in the space itself. -/
theorem ClopenMatchingOn.everywhere {h : ι → PartialHomeomorph V V} {P : ι → Set V}
    (hP : ClopenMatchingOn h Set.univ P) :
    (∀ i, P i ⊆ (h i).source ∧ IsClopen (P i) ∧ IsClopen (h i '' P i)) ∧
      ∀ v, ∃! s, v ∈ piece h P s :=
  ⟨fun i => ⟨hP.dom i, hP.isClopen_piece isClopen_univ (i, true),
    hP.isClopen_piece isClopen_univ (i, false)⟩, fun v => hP.unique v (Set.mem_univ v)⟩

/-- **A countable cover by compact partial transversals** gives a clopen matching everywhere. No
separability is needed (end of Section 5.3). -/
theorem theoremC_b_everywhere [T2Space V]
    (hbase : TopologicalSpace.IsTopologicalBasis {C : Set V | IsClopen C})
    (h : ι → PartialHomeomorph V V) (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h)
    {e : ℝ} (he : 0 < e) (hT : T (labelGraph h) e 1) {κ : Type*} [Countable κ]
    (K : κ → Set V) (hK : ∀ j, IsCompact (K j))
    (hKt : ∀ j, IsPartialTransversal (labelGraph h) (K j)) (hcov : ⋃ j, K j = Set.univ) :
    ∃ P : ι → Set V, (∀ i, P i ⊆ (h i).source ∧ IsClopen (P i) ∧ IsClopen (h i '' P i)) ∧
      ∀ v, ∃! s, v ∈ piece h P s := by
  obtain ⟨U, _, hKU, _, ⟨P, hP⟩, _⟩ := theoremC_b hbase h hne hLS he hT K hK hKt
    (κ' := Empty) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim)
    fun j => j.elim
  have hU : U = Set.univ := Set.eq_univ_of_univ_subset (hcov ▸ Set.iUnion_subset hKU)
  subst hU
  exact ⟨P, hP.everywhere⟩

/-- On a separable space the open set of Theorem C(b) can also be taken dense: add the points of a
countable dense set to the list of compact sets (end of Section 5.3). -/
theorem theoremC_b_dense [T2Space V] [TopologicalSpace.SeparableSpace V]
    (hbase : TopologicalSpace.IsTopologicalBasis {C : Set V | IsClopen C})
    (h : ι → PartialHomeomorph V V) (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h)
    {e : ℝ} (he : 0 < e) (hT : T (labelGraph h) e 1) {κ κ' : Type*} [Countable κ] [Countable κ']
    (K : κ → Set V) (hK : ∀ j, IsCompact (K j))
    (hKt : ∀ j, IsPartialTransversal (labelGraph h) (K j)) (𝓘 : κ' → Set (Set V))
    (h𝓘 : ∀ j, IsSigmaIdeal (𝓘 j)) (Λ : κ' → Set V) (hΛ : ∀ j, LindelofSpace (Λ j))
    (hΛI : ∀ j, Λ j ∉ 𝓘 j) :
    ∃ U, IsOpen U ∧ Dense U ∧ (∀ j, K j ⊆ U) ∧ (∀ j, U ∉ 𝓘 j) ∧ (∃ P, ClopenMatchingOn h U P) ∧
      ∃ M : ((labelGraph h).induce Uᶜ).Subgraph, M.IsPerfectMatching := by
  obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense V
  haveI : Countable D := hD
  obtain ⟨U, hU, hKU, hUI, hP, hM⟩ := theoremC_b hbase h hne hLS he hT
    (Sum.elim K fun d : D => {(d : V)})
    (by
      rintro (j | d)
      exacts [hK j, isCompact_singleton])
    (by
      rintro (j | d)
      · exact hKt j
      · intro x hx y hy _
        exact (Set.mem_singleton_iff.1 hx).trans (Set.mem_singleton_iff.1 hy).symm)
    𝓘 h𝓘 Λ hΛ hΛI
  exact ⟨U, hU, hDd.mono fun d hd => hKU (Sum.inr ⟨d, hd⟩) rfl, fun j => hKU (Sum.inl j), hUI, hP,
    hM⟩

theorem piece_eq_of_labels (h : ι → PartialHomeomorph V V)
    (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h) {c : V → ι × Bool}
    (hdom : ∀ v, v ∈ (signed h hne hLS).dom (c v))
    (hinv : ∀ v, c ((signed h hne hLS).act (c v) v) = (signed h hne hLS).inv (c v))
    (s : ι × Bool) : piece h (fun i => {v | c v = (i, true)}) s = {v | c v = s} := by
  obtain ⟨i, _ | _⟩ := s
  · ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      have h1 := hinv u
      rw [show c u = (i, true) from hu] at h1
      exact h1
    · intro hv
      have h1 := hinv v
      have h2 := hdom v
      rw [show c v = (i, false) from hv] at h1 h2
      exact ⟨(h i).symm v, h1, (h i).toPartialEquiv.right_inv h2⟩
  · rfl

/-- **The property of Baire** (end of Section 5.3). On a separable space the open set `U` of Theorem C(b), with all its
requests, can also be taken dense. After an ordinary completion the sets `P i` and `h i (P i)` partition the whole
space, and outside the closed nowhere dense set `Uᶜ` each of them agrees with an open set. In particular they all
have the property of Baire. -/
theorem theoremC_b_baire [T2Space V] [TopologicalSpace.SeparableSpace V]
    (hbase : TopologicalSpace.IsTopologicalBasis {C : Set V | IsClopen C})
    (h : ι → PartialHomeomorph V V) (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h)
    {e : ℝ} (he : 0 < e) (hT : T (labelGraph h) e 1) {κ κ' : Type*} [Countable κ] [Countable κ']
    (K : κ → Set V) (hK : ∀ j, IsCompact (K j))
    (hKt : ∀ j, IsPartialTransversal (labelGraph h) (K j)) (𝓘 : κ' → Set (Set V))
    (h𝓘 : ∀ j, IsSigmaIdeal (𝓘 j)) (Λ : κ' → Set V) (hΛ : ∀ j, LindelofSpace (Λ j))
    (hΛI : ∀ j, Λ j ∉ 𝓘 j) :
    ∃ (U : Set V) (P : ι → Set V), (IsOpen U ∧ Dense U ∧ (∀ j, K j ⊆ U) ∧ ∀ j, U ∉ 𝓘 j) ∧
      (∀ i, P i ⊆ (h i).source) ∧ (∀ v, ∃! s, v ∈ piece h P s) ∧ IsNowhereDense Uᶜ ∧
      (∀ s, ∃ O, IsOpen O ∧ symmDiff (piece h P s) O ⊆ Uᶜ) ∧ ∀ s, BaireMeasurableSet (piece h P s) := by
  have hgr := signed_graph h hne hLS
  have hT' : TutteMargin (signed h hne hLS).graph Set.univ e := by
    rw [hgr]
    exact (cutoffMargin_one_iff he.le).1 (T_iff.1 hT)
  obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense V
  haveI : Countable D := hD
  -- add the points of a countable dense set to the list of the compact sets
  obtain ⟨U, hU, hKU, hUI, ⟨c, hc⟩, μ, hμ⟩ := compact_ideals_labels (signed h hne hLS)
    (fun x U hU hx => by
      obtain ⟨C, hC, hxC, hCU⟩ := hbase.exists_subset_of_mem_open hx hU
      exact ⟨C, hC, hxC, hCU⟩) he hT' (K := Sum.elim K fun d : D => {(d : V)})
    (by
      rintro (j | d)
      exacts [hK j, isCompact_singleton])
    (by
      rintro (j | d)
      · rw [hgr]
        exact hKt j
      · exact fun x hx y hy _ => (Set.mem_singleton_iff.1 hx).trans (Set.mem_singleton_iff.1 hy).symm)
    h𝓘 (fun j => isLindelof_of_lindelofSpace (hΛ j)) hΛI
  have hUd : Dense U := hDd.mono fun d hd => hKU (Sum.inr ⟨d, hd⟩) rfl
  have hUr : IsOpen U ∧ Dense U ∧ (∀ j, K j ⊆ U) ∧ ∀ j, U ∉ 𝓘 j :=
    ⟨hU, hUd, fun j => hKU (Sum.inl j), hUI⟩
  have hN : IsNowhereDense Uᶜ := by
    rw [hU.isClosed_compl.isNowhereDense_iff]
    exact interior_eq_empty_iff_dense_compl.2 (by rwa [compl_compl])
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨U, fun _ => ∅, hUr, fun _ => Set.empty_subset _, fun v => (hV.false v).elim, hN,
      fun s => ⟨∅, isOpen_empty, fun v => (hV.false v).elim⟩, fun s => ?_⟩
    rw [Set.eq_empty_of_isEmpty (piece h (fun _ => ∅) s)]
    exact isOpen_empty.baireMeasurableSet
  haveI := nonempty_labels _ (hT'.tutte he.le)
  obtain ⟨c', hdom, hinv, hO⟩ := exists_completion _ hc hμ
  have hpiece := piece_eq_of_labels h hne hLS hdom hinv
  refine ⟨U, fun i => {v | c' v = (i, true)}, hUr, fun i v hv => ?_, fun v => ⟨c' v, ?_, ?_⟩, hN,
    fun s => ?_, fun s => ?_⟩
  · have h1 := hdom v
    rw [show c' v = (i, true) from hv] at h1
    exact h1
  · change v ∈ piece h _ (c' v)
    rw [hpiece]
    rfl
  · intro s hs
    change v ∈ piece h _ s at hs
    rw [hpiece] at hs
    exact Eq.symm hs
  · rw [hpiece]
    exact hO s
  · rw [hpiece]
    obtain ⟨O, hO, hOs⟩ := hO s
    refine BaireMeasurableSet.iff_residualEq_isOpen.2 ⟨O, hO, ?_⟩
    have h1 : U ∈ residual V := residual_of_dense_open hU hUd
    filter_upwards [h1] with v hv
    refine ⟨fun h2 => ?_, fun h2 => ?_⟩
    · by_contra h3
      exact hOs (Or.inl ⟨h2, h3⟩) hv
    · by_contra h3
      exact hOs (Or.inr ⟨h2, h3⟩) hv

/-- **Extremally disconnected spaces** (end of Section 5.3). On a separable extremally disconnected
space a positive Tutte margin gives a clopen matching everywhere. -/
theorem theoremC_b_extremallyDisconnected [T2Space V] [TopologicalSpace.SeparableSpace V]
    [ExtremallyDisconnected V]
    (hbase : TopologicalSpace.IsTopologicalBasis {C : Set V | IsClopen C})
    (h : ι → PartialHomeomorph V V) (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h)
    {e : ℝ} (he : 0 < e) (hT : T (labelGraph h) e 1) :
    ∃ P : ι → Set V, (∀ i, P i ⊆ (h i).source ∧ IsClopen (P i) ∧ IsClopen (h i '' P i)) ∧
      ∀ v, ∃! s, v ∈ piece h P s := by
  obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense V
  haveI : Countable D := hD
  obtain ⟨U, hU, hDU, _, ⟨c, hc⟩, _⟩ := compact_ideals_labels (signed h hne hLS)
    (fun x U hU hx => by
      obtain ⟨C, hC, hxC, hCU⟩ := hbase.exists_subset_of_mem_open hx hU
      exact ⟨C, hC, hxC, hCU⟩) he
    (by rw [signed_graph]; exact (cutoffMargin_one_iff he.le).1 (T_iff.1 hT))
    (K := fun d : D => {(d : V)}) (fun d => isCompact_singleton)
    (fun d x hx y hy _ => (Set.mem_singleton_iff.1 hx).trans (Set.mem_singleton_iff.1 hy).symm)
    (κ' := Empty) (𝓘 := fun j => j.elim) (fun j => j.elim) (Λ := fun j => j.elim)
    (fun j => j.elim) fun j => j.elim
  obtain ⟨c', hc'⟩ := exists_everywhere_of_dense _ (hDd.mono fun d hd => hDU ⟨d, hd⟩ rfl) hc
  exact ⟨_, (clopenMatchingOn_of_labels h hne hLS hc').everywhere⟩

/-- **Theorem O from Theorem C(b)**, as in Section 2.4: on a countable space the points themselves
are countably many compact partial transversals. -/
theorem theoremO_of_theoremC_b [T2Space V] [RegularSpace V] [Countable V]
    (h : ι → PartialHomeomorph V V) (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h)
    {e : ℝ} (he : 0 < e) (hT : T (labelGraph h) e 1) :
    ∃ P : ι → Set V, (∀ i, P i ⊆ (h i).source ∧ IsClopen (P i) ∧ IsClopen (h i '' P i)) ∧
      ∀ v, ∃! s, v ∈ piece h P s :=
  theoremC_b_everywhere
    (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ hC => hC.2) fun x U hx hU => by
      obtain ⟨C, hC, hxC, hCU⟩ := exists_clopen_base x U hU hx
      exact ⟨C, hC, hxC, hCU⟩) h hne hLS he hT (fun v : V => {v}) (fun _ => isCompact_singleton)
    (fun v x hx y hy _ => (Set.mem_singleton_iff.1 hx).trans (Set.mem_singleton_iff.1 hy).symm)
    (Set.iUnion_of_singleton V)

end Statements

end Paper1
