import Paper1.Cutoff
import Paper1.Limit
import Paper1.Paper
import Paper1.Separated
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Paper 1: Theorem C(c), closed sets with a local bound

`theoremC_c` is the paper's statement, with the distances `s j = 2 t j`. `theoremC_c_general` allows any
distances with `s j ≥ 2 t j` and `s j ≥ t j + 2`. By `two_le_cutoff` this includes the paper's choice.
-/

namespace Paper1

open Topology

section Labels

variable {V σ : Type*} [TopologicalSpace V]

/-- **Theorem C(c)** for signed labels. The sequences are used at the indices `j + 1`, and `t 0` is
the first cutoff. -/
theorem closed_sets_labels (L : Labels V σ) [T2Space V] [SecondCountableTopology V]
    (hbase : ∀ (x : V) (U : Set V), IsOpen U → x ∈ U → ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ U)
    {e : ℝ} {t m s : ℕ → ℕ} (hT : CutoffMargin L.graph Set.univ e (t 0))
    (ht : ∀ j, 1 ≤ t (j + 1)) (hmono : ∀ j, t j ≤ t (j + 1))
    (hs : ∀ j, 2 * t (j + 1) ≤ s (j + 1)) (hs' : ∀ j, t (j + 1) + 2 ≤ s (j + 1))
    (hsum : ∀ n, ∑ j ∈ Finset.range n, 2 * (m (j + 1) : ℝ) / t (j + 1) ≤ e)
    {K : ℕ → Set V} (hK : ∀ j, IsClosed (K (j + 1)))
    (hsep : ∀ j, ∀ x ∈ K (j + 1), ∀ y ∈ K (j + 1),
      y ∈ ball L.graph Set.univ {x} (s (j + 1)) → y = x)
    (hret : ∀ j, ∀ x ∈ K (j + 1), ∃ Q ∈ 𝓝 x, ∀ y ∈ Q, ∀ E : Finset V,
      (∀ z ∈ E, z ∈ Q ∧ z ∈ ball L.graph Set.univ {y} (s (j + 1))) → E.card ≤ m (j + 1)) :
    ∃ U, IsOpen U ∧ (∀ j, K (j + 1) ⊆ U) ∧ (∃ c, IsClopenMatching L U c) ∧
      ∃ μ, IsMatchingOn L.graph Uᶜ μ := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨∅, isOpen_empty, fun j v => (hV.false v).elim,
      ⟨fun v => (hV.false v).elim, fun v => (hV.false v).elim, fun v => (hV.false v).elim,
        fun v => (hV.false v).elim, fun v => (hV.false v).elim⟩,
      ⟨id, fun v => (hV.false v).elim, fun v => (hV.false v).elim, fun v => (hV.false v).elim⟩⟩
  haveI : Nonempty σ := by
    obtain ⟨μ, hμ⟩ := exists_matching_of_tutte (fun a _ => L.locFinite Set.univ a) hT.tutte
    obtain ⟨l, _⟩ := hμ.adj hV.some (Set.mem_univ _)
    exact ⟨l⟩
  -- the margins `e_j`
  let ε : ℕ → ℝ := fun j => e - ∑ i ∈ Finset.range j, 2 * (m (i + 1) : ℝ) / t (i + 1)
  have hε : ∀ j, ε (j + 1) = ε j - 2 * (m (j + 1) : ℝ) / t (j + 1) := fun j => by
    simp only [ε, Finset.sum_range_succ]
    ring
  have hε0 : ∀ j, 2 * (m (j + 1) : ℝ) / t (j + 1) ≤ ε j := fun j => by
    have h := hsum (j + 1)
    rw [Finset.sum_range_succ] at h
    simp only [ε]
    linarith
  have step : ∀ (j : ℕ) (W : Set V), ∃ (Z : Set V) (c : V → σ),
      IsClopen W ∧ CutoffMargin L.graph W (ε j) (t j) →
      Z ⊆ W ∧ K (j + 1) ∩ W ⊆ Z ∧ IsClopenMatching L Z c ∧ IsClopen (W \ Z) ∧
        CutoffMargin L.graph (W \ Z) (ε (j + 1)) (t (j + 1)) := by
    intro j W
    by_cases h : IsClopen W ∧ CutoffMargin L.graph W (ε j) (t j)
    · obtain ⟨hW, hTW⟩ := h
      have hball : ∀ (P : Set V) r, ball L.graph W P r ⊆ ball L.graph Set.univ P r :=
        fun P r => ball_mono_left (Set.subset_univ W) r
      obtain ⟨Z, c, hZ, hZW, hKZ, hc, hTZ⟩ := cutoff_step L hbase hW hTW (hmono j) (ht j) (hs j)
        (hs' j) (hε0 j) ((hK j).inter hW.1) Set.inter_subset_right
        (fun x hx y hy hxy => hsep j x hx.1 y hy.1 (hball _ _ hxy))
        (fun x hx => by
          obtain ⟨Q, hQ, h⟩ := hret j x hx.1
          exact ⟨Q, hQ, fun y hy E hE => h y hy E fun z hz =>
            ⟨(hE z hz).1, hball _ _ (hE z hz).2⟩⟩)
      exact ⟨Z, c, fun _ => ⟨hZW, hKZ, hc, hW.diff hZ, by rw [hε]; exact hTZ⟩⟩
    · exact ⟨∅, fun _ => Classical.arbitrary σ, fun h' => absurd h' h⟩
  choose Z c hstep using step
  let W : ℕ → Set V := fun n => Nat.rec Set.univ (fun j W => W \ Z j W) n
  have hWs : ∀ n, W (n + 1) = W n \ Z n (W n) := fun n => rfl
  have hW : ∀ n, IsClopen (W n) ∧ CutoffMargin L.graph (W n) (ε n) (t n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨isClopen_univ, ?_⟩
      have h : ε 0 = e := by simp [ε]
      rw [h]
      exact hT
    | succ n ih =>
      rw [hWs]
      exact (hstep n (W n) ih).2.2.2
  obtain ⟨hU, hc, hTU⟩ := exists_limit L (W := W) (Z := fun n => Z n (W n))
    (c := fun n => c n (W n)) rfl hWs (fun n => (hstep n _ (hW n)).1)
    (fun n => (hstep n _ (hW n)).2.2.1) fun n => (hW n).2.tutte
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

/-- **The cutoffs `t j` with `j ≥ 1` are at least 2** (Section 6.3). Otherwise the first cutoff is 1 too, and
the test whose cut is a single vertex gives `1 ≥ e ≥ 2 m / t ≥ 2`. -/
theorem two_le_cutoff {V : Type*} {G : SimpleGraph V} {e : ℝ} {t₀ t m : ℕ} (v : V) (hT : T G e t₀)
    (ht₀ : 1 ≤ t₀) (ht : t₀ ≤ t) (hm : 1 ≤ m) (he : 2 * (m : ℝ) / t ≤ e) : 2 ≤ t := by
  classical
  by_contra h
  obtain rfl : t = 1 := by omega
  have e1 : testSet ({v} : Finset V) ∅ = {v} := by
    ext x
    simp [mem_testSet]
  have h1 := (hT {v} ∅ fun c hc => absurd hc (Finset.notMem_empty c)).2 (by
    rw [e1]
    haveI : Nonempty ((({v} : Finset V) : Set V)) := ⟨⟨v, by simp⟩⟩
    refine ⟨fun a b => ?_⟩
    have h2 : a = b := by
      have ha : a.1 = v := by simpa using a.2
      have hb : b.1 = v := by simpa using b.2
      exact Subtype.ext (ha.trans hb.symm)
    rw [h2]) (by
    rw [e1, Finset.card_singleton]
    exact ht)
  rw [e1, Finset.card_singleton, Finset.card_empty] at h1
  have h3 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  push_cast at h1 he
  linarith

section Statements

variable {V ι : Type*} [TopologicalSpace V]

/-- **A clopen matching on `U`** (Section 1.3): `U` is partitioned into the sets `P i` and
`h i (P i)`, where `P i` lies in the domain of `h i` and all pieces are relatively clopen in `U`. -/
structure ClopenMatchingOn (h : ι → PartialHomeomorph V V) (U : Set V) (P : ι → Set V) :
    Prop where
  dom : ∀ i, P i ⊆ (h i).source
  sub : ∀ s, piece h P s ⊆ U
  clopen : ∀ s, IsClopen (Subtype.val ⁻¹' piece h P s : Set U)
  unique : ∀ v ∈ U, ∃! s, v ∈ piece h P s

/-- If `U` is clopen, the pieces are clopen in the whole space. -/
theorem ClopenMatchingOn.isClopen_piece {h : ι → PartialHomeomorph V V} {U : Set V}
    {P : ι → Set V} (H : ClopenMatchingOn h U P) (hU : IsClopen U) (s : ι × Bool) :
    IsClopen (piece h P s) := by
  have e : piece h P s = Subtype.val '' (Subtype.val ⁻¹' piece h P s : Set U) := by
    rw [Subtype.image_preimage_coe, Set.inter_eq_right.2 (H.sub s)]
  rw [e]
  exact ⟨hU.1.isClosedMap_subtype_val _ (H.clopen s).1,
    hU.2.isOpenMap_subtype_val _ (H.clopen s).2⟩

theorem clopenMatchingOn_of_labels (h : ι → PartialHomeomorph V V)
    (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h) {U : Set V} {c : V → ι × Bool}
    (hc : IsClopenMatching (signed h hne hLS) U c) :
    ClopenMatchingOn h U fun i => {v | v ∈ U ∧ c v = (i, true)} := by
  have himg : ∀ i, h i '' {v | v ∈ U ∧ c v = (i, true)} = {v | v ∈ U ∧ c v = (i, false)} := by
    intro i
    ext v
    constructor
    · rintro ⟨u, ⟨huU, hu⟩, rfl⟩
      have h1 := hc.inv u huU
      have h2 := hc.mem u huU
      rw [hu] at h1 h2
      exact ⟨h2, h1⟩
    · rintro ⟨hvU, hv⟩
      have h1 := hc.inv v hvU
      have h2 := hc.dom v hvU
      have h3 := hc.mem v hvU
      rw [hv] at h1 h2 h3
      exact ⟨(h i).symm v, ⟨h3, h1⟩, (h i).toPartialEquiv.right_inv h2⟩
  have hpiece : ∀ s v, v ∈ piece h (fun i => {v | v ∈ U ∧ c v = (i, true)}) s ↔
      v ∈ U ∧ c v = s := by
    rintro ⟨i, _ | _⟩ v
    · change v ∈ h i '' {v | v ∈ U ∧ c v = (i, true)} ↔ _
      rw [himg i]
      exact Iff.rfl
    · exact Iff.rfl
  have hloc : IsLocallyConstant fun v : U => c v :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun v => by
      filter_upwards [continuous_subtype_val.continuousAt.eventually (hc.loc v v.2)] with u hu
      exact hu.2
  refine ⟨?_, fun s v hv => ((hpiece s v).1 hv).1, fun s => ?_, fun v hv =>
    ⟨c v, (hpiece _ v).2 ⟨hv, rfl⟩, fun s hs => ((hpiece s v).1 hs).2.symm⟩⟩
  · rintro i v ⟨hvU, hv⟩
    have h2 := hc.dom v hvU
    rw [hv] at h2
    exact h2
  · have e : (Subtype.val ⁻¹' piece h (fun i => {v | v ∈ U ∧ c v = (i, true)}) s : Set U) =
        {v : U | c v = s} := by
      ext v
      exact ⟨fun hv => ((hpiece s v).1 hv).2, fun hv => (hpiece s v).2 ⟨v.2, hv⟩⟩
    rw [e]
    exact hloc.isClopen_fiber s

/-- The partner function of a matching gives a perfect matching in Mathlib's sense. -/
theorem exists_perfectMatching {V : Type*} {G : SimpleGraph V} {W : Set V} {μ : V → V}
    (h : IsMatchingOn G W μ) : ∃ M : (G.induce W).Subgraph, M.IsPerfectMatching := by
  let M : (G.induce W).Subgraph :=
    { verts := Set.univ
      Adj := fun a b => μ a = b
      adj_sub := fun {a b} hab => by
        change G.Adj a b
        rw [← hab]
        exact h.adj a a.2
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun a b hab => by
        change μ b = a
        rw [← hab]
        exact h.invol a a.2⟩ }
  refine ⟨M, fun v _ => ⟨⟨μ v, h.mem v v.2⟩, rfl, fun w hw => Subtype.ext ?_⟩, fun v =>
    Set.mem_univ v⟩
  exact Eq.symm hw

/-- **Theorem C(c) for other distances.** The statement of `theoremC_c` with any `s j` such that
`s j ≥ 2 t j` and `s j ≥ t j + 2`. -/
theorem theoremC_c_general [T2Space V] [SecondCountableTopology V]
    (hbase : TopologicalSpace.IsTopologicalBasis {C : Set V | IsClopen C})
    (h : ι → PartialHomeomorph V V) (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h)
    {e : ℝ} (t m s : ℕ → ℕ) (ht : 1 ≤ t 0) (hT : T (labelGraph h) e (t 0))
    (hmono : ∀ j, t j ≤ t (j + 1)) (hs : ∀ j, 2 * t (j + 1) ≤ s (j + 1))
    (hs' : ∀ j, t (j + 1) + 2 ≤ s (j + 1))
    (hsum : Summable fun j => 2 * (m (j + 1) : ℝ) / t (j + 1))
    (hlt : ∑' j, 2 * (m (j + 1) : ℝ) / t (j + 1) < e)
    (K : ℕ → Set V) (hK : ∀ j, IsClosed (K (j + 1)))
    (hsep : ∀ j, ∀ x ∈ K (j + 1), ∀ y ∈ K (j + 1), x ≠ y →
      (s (j + 1) : ℕ∞) < (labelGraph h).edist x y)
    (hret : ∀ j, ∀ x ∈ K (j + 1), ∃ Q, IsClopen Q ∧ x ∈ Q ∧ ∀ y ∈ Q,
      (Q ∩ {z | (labelGraph h).edist y z ≤ (s (j + 1) : ℕ∞)}).encard ≤ m (j + 1)) :
    ∃ U, IsOpen U ∧ (∀ j, K (j + 1) ⊆ U) ∧ (∃ P, ClopenMatchingOn h U P) ∧
      ∃ M : ((labelGraph h).induce Uᶜ).Subgraph, M.IsPerfectMatching := by
  have hgr := signed_graph h hne hLS
  have ht' : ∀ j, 1 ≤ t j := by
    intro j
    induction j with
    | zero => exact ht
    | succ j ih => exact ih.trans (hmono j)
  obtain ⟨U, hU, hKU, ⟨c, hc⟩, μ, hμ⟩ := closed_sets_labels (signed h hne hLS)
    (fun x U hU hx => by
      obtain ⟨C, hC, hxC, hCU⟩ := hbase.exists_subset_of_mem_open hx hU
      exact ⟨C, hC, hxC, hCU⟩)
    (e := e) (t := t) (m := m) (s := s) (K := K)
    (by rw [hgr]; exact T_iff.1 hT) (fun j => ht' (j + 1)) hmono hs hs'
    (fun n => (hsum.sum_le_tsum (Finset.range n) fun j _ => by positivity).trans hlt.le) hK
    (fun j x hx y hy hxy => by
      rw [hgr, mem_ball_univ_iff] at hxy
      by_contra hne
      exact absurd hxy (not_le.2 (hsep j x hx y hy fun h => hne h.symm)))
    (fun j x hx => by
      obtain ⟨Q, hQ, hxQ, hy⟩ := hret j x hx
      refine ⟨Q, hQ.2.mem_nhds hxQ, fun y hyQ E hE => ?_⟩
      have h1 : (E : Set V) ⊆ Q ∩ {z | (labelGraph h).edist y z ≤ (s (j + 1) : ℕ∞)} := by
        intro z hz
        obtain ⟨h2, h3⟩ := hE z (Finset.mem_coe.1 hz)
        rw [hgr, mem_ball_univ_iff] at h3
        exact ⟨h2, h3⟩
      have h2 := (Set.encard_le_encard h1).trans (hy y hyQ)
      rw [Set.encard_coe_eq_coe_finsetCard] at h2
      exact_mod_cast h2)
  rw [hgr] at hμ
  exact ⟨U, hU, hKU, ⟨_, clopenMatchingOn_of_labels h hne hLS hc⟩, exists_perfectMatching hμ⟩

/-- **Theorem C(c) (closed sets with a local bound).** `V` is a second countable Hausdorff space
with a clopen base, the labels satisfy (LS), and `G` satisfies `T(e, t 0)`. For `j ≥ 1` the integers
`t j` do not decrease, `m j ≥ 1`, and the sum of `2 m j / t j` is less than `e`. The sets `K j` are closed,
with distinct points at distance greater than `s j = 2 t j`. Each point of `K j` has a clopen
neighborhood `Q` with `|Q ∩ B(y, s j)| ≤ m j` for all `y ∈ Q`. Then an open set `U` containing all
the `K j` has a clopen matching, and the graph on the complement of `U` has an ordinary perfect
matching. The requirement `e > 0` in the paper follows from the bound on the sum. -/
theorem theoremC_c [T2Space V] [SecondCountableTopology V]
    (hbase : TopologicalSpace.IsTopologicalBasis {C : Set V | IsClopen C})
    (h : ι → PartialHomeomorph V V) (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h)
    {e : ℝ} (t m : ℕ → ℕ) (ht : 1 ≤ t 0) (hT : T (labelGraph h) e (t 0))
    (hmono : ∀ j, t j ≤ t (j + 1)) (hm : ∀ j, 1 ≤ m (j + 1))
    (hsum : Summable fun j => 2 * (m (j + 1) : ℝ) / t (j + 1))
    (hlt : ∑' j, 2 * (m (j + 1) : ℝ) / t (j + 1) < e)
    (K : ℕ → Set V) (hK : ∀ j, IsClosed (K (j + 1)))
    (hsep : ∀ j, ∀ x ∈ K (j + 1), ∀ y ∈ K (j + 1), x ≠ y →
      ((2 * t (j + 1) : ℕ) : ℕ∞) < (labelGraph h).edist x y)
    (hret : ∀ j, ∀ x ∈ K (j + 1), ∃ Q, IsClopen Q ∧ x ∈ Q ∧ ∀ y ∈ Q,
      (Q ∩ {z | (labelGraph h).edist y z ≤ ((2 * t (j + 1) : ℕ) : ℕ∞)}).encard ≤ m (j + 1)) :
    ∃ U, IsOpen U ∧ (∀ j, K (j + 1) ⊆ U) ∧ (∃ P, ClopenMatchingOn h U P) ∧
      ∃ M : ((labelGraph h).induce Uᶜ).Subgraph, M.IsPerfectMatching := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
  · exact theoremC_c_general hbase h hne hLS t m (fun j => 2 * t j + 2) ht hT hmono
      (fun j => by omega) (fun j => by omega) hsum hlt K hK (fun j x => (hV.false x).elim)
      fun j x => (hV.false x).elim
  have ht2 : ∀ j, 2 ≤ t (j + 1) := fun j =>
    two_le_cutoff v hT ht (monotone_nat_of_le_succ hmono (Nat.zero_le _)) (hm j)
      ((hsum.le_tsum j fun i _ => by positivity).trans hlt.le)
  exact theoremC_c_general hbase h hne hLS t m (fun j => 2 * t j) ht hT hmono (fun j => le_rfl)
    (fun j => by have := ht2 j; omega) hsum hlt K hK hsep hret

/-- If `K` is clopen, separation gives the return bound with `m = 1`. -/
theorem return_bound_of_clopen {G : SimpleGraph V} {K : Set V} (hK : IsClopen K) {s : ℕ∞}
    (hsep : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → s < G.edist x y) :
    ∀ x ∈ K, ∃ Q, IsClopen Q ∧ x ∈ Q ∧ ∀ y ∈ Q,
      (Q ∩ {z | G.edist y z ≤ s}).encard ≤ ((1 : ℕ) : ℕ∞) := by
  refine fun x hx => ⟨K, hK, hx, fun y hy => ?_⟩
  have h1 : K ∩ {z | G.edist y z ≤ s} ⊆ {y} := by
    rintro z ⟨hz, hyz⟩
    by_contra hne
    exact absurd hyz (not_le.2 (hsep y hy z hz fun h => hne h.symm))
  refine (Set.encard_le_encard h1).trans ?_
  rw [Set.encard_singleton]
  simp

/-- **The case used for Theorem B.** If the sets `K j` are clopen, the return bound holds with
`m j = 1`. -/
theorem theoremC_c_clopen [T2Space V] [SecondCountableTopology V]
    (hbase : TopologicalSpace.IsTopologicalBasis {C : Set V | IsClopen C})
    (h : ι → PartialHomeomorph V V) (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h)
    {e : ℝ} (t : ℕ → ℕ) (ht : 1 ≤ t 0) (hT : T (labelGraph h) e (t 0))
    (hmono : ∀ j, t j ≤ t (j + 1)) (hsum : Summable fun j => 2 / (t (j + 1) : ℝ))
    (hlt : ∑' j, 2 / (t (j + 1) : ℝ) < e) (K : ℕ → Set V) (hK : ∀ j, IsClopen (K (j + 1)))
    (hsep : ∀ j, ∀ x ∈ K (j + 1), ∀ y ∈ K (j + 1), x ≠ y →
      ((2 * t (j + 1) : ℕ) : ℕ∞) < (labelGraph h).edist x y) :
    ∃ U, IsOpen U ∧ (∀ j, K (j + 1) ⊆ U) ∧ (∃ P, ClopenMatchingOn h U P) ∧
      ∃ M : ((labelGraph h).induce Uᶜ).Subgraph, M.IsPerfectMatching := by
  refine theoremC_c hbase h hne hLS t (fun _ => 1) ht hT hmono (fun _ => le_rfl) (by simpa using hsum)
    (by simpa using hlt) K (fun j => (hK j).1) hsep fun j => ?_
  exact return_bound_of_clopen (hK j) (hsep j)

/-- If the prescribed sets cover the space, the clopen matching is everywhere. -/
theorem theoremC_c_everywhere [T2Space V] [SecondCountableTopology V]
    (hbase : TopologicalSpace.IsTopologicalBasis {C : Set V | IsClopen C})
    (h : ι → PartialHomeomorph V V) (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h)
    {e : ℝ} (t m : ℕ → ℕ) (ht : 1 ≤ t 0) (hT : T (labelGraph h) e (t 0))
    (hmono : ∀ j, t j ≤ t (j + 1)) (hm : ∀ j, 1 ≤ m (j + 1))
    (hsum : Summable fun j => 2 * (m (j + 1) : ℝ) / t (j + 1))
    (hlt : ∑' j, 2 * (m (j + 1) : ℝ) / t (j + 1) < e)
    (K : ℕ → Set V) (hK : ∀ j, IsClosed (K (j + 1)))
    (hsep : ∀ j, ∀ x ∈ K (j + 1), ∀ y ∈ K (j + 1), x ≠ y →
      ((2 * t (j + 1) : ℕ) : ℕ∞) < (labelGraph h).edist x y)
    (hret : ∀ j, ∀ x ∈ K (j + 1), ∃ Q, IsClopen Q ∧ x ∈ Q ∧ ∀ y ∈ Q,
      (Q ∩ {z | (labelGraph h).edist y z ≤ ((2 * t (j + 1) : ℕ) : ℕ∞)}).encard ≤ m (j + 1))
    (hcov : ⋃ j, K (j + 1) = Set.univ) :
    ∃ P : ι → Set V, (∀ i, P i ⊆ (h i).source ∧ IsClopen (P i) ∧ IsClopen (h i '' P i)) ∧
      ∀ v, ∃! s, v ∈ piece h P s := by
  obtain ⟨U, _, hKU, ⟨P, hP⟩, _⟩ :=
    theoremC_c hbase h hne hLS t m ht hT hmono hm hsum hlt K hK hsep hret
  have hU : U = Set.univ := Set.eq_univ_of_univ_subset (hcov ▸ Set.iUnion_subset hKU)
  subst hU
  exact ⟨P, fun i => ⟨hP.dom i, hP.isClopen_piece isClopen_univ (i, true),
    hP.isClopen_piece isClopen_univ (i, false)⟩, fun v => hP.unique v (Set.mem_univ v)⟩

end Statements

end Paper1
