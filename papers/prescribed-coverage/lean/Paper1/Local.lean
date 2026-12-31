import Paper1.Labels
import Paper1.TutteLF

/-!
# Paper 1: local removal (Lemma 4.1)
-/

namespace Paper1

open Topology

/-- With a positive margin, one vertex can be deleted without violating Tutte's condition. -/
theorem TutteMargin.tutte_erase {V : Type*} {G : SimpleGraph V} {W : Set V} {e : ℝ} (he : 0 < e)
    (hT : TutteMargin G W e) {v : V} (hv : v ∈ W) : Tutte G (W \ {v}) := by
  classical
  intro S C hS hC
  have hvS : v ∉ S := fun h => (hS v h).2 rfl
  have h1 := hT (insert v S) C
    (fun x hx => (Finset.mem_insert.1 hx).elim (fun h => h ▸ hv) (fun h => (hS x h).1))
    (fun c hc => by
      have h : IsOddComp G W (S ∪ {v}) c := IsOddComp.of_diff (Q := {v}) (by simpa using hC c hc)
      rwa [Finset.union_comm, ← Finset.insert_eq] at h)
  rw [Finset.card_insert_of_notMem hvS] at h1
  have h2 : 0 < e * (((S.card + 1 : ℕ) : ℝ) + ∑ c ∈ C, (c.card : ℝ)) := by positivity
  have h3 : (C.card : ℝ) < S.card + 1 := by
    push_cast at h1 h2
    linarith
  exact Nat.lt_succ_iff.1 (by exact_mod_cast h3)

/-- **Lemma 3.2(a)**, for a graph with a positive margin. -/
theorem exists_rays {V : Type*} {G : SimpleGraph V} {W : Set V} {e : ℝ} (he : 0 < e)
    (hT : TutteMargin G W e) (hlf : ∀ a ∈ W, {b | b ∈ W ∧ G.Adj a b}.Finite) {m : V → V}
    (hm : IsMatchingOn G W m) : ∀ v ∈ W, ∃ ρ, IsRay G m W v ρ := by
  intro v hv
  obtain ⟨m', hm'⟩ := exists_matching_of_tutte (W := W \ {v})
    (fun a ha => (hlf a ha.1).subset (by rintro b ⟨hb, h⟩; exact ⟨hb.1, h⟩)) (hT.tutte_erase he hv)
  obtain ⟨ρ, h0, h1, h2, h3, h4⟩ := exists_ray hm hv hm'
  exact ⟨ρ, h0, h1, h2, h3, h4⟩

/-- The component of `x` in `G ↾ W`: the vertices that finite paths inside `W` reach from `x`. -/
def componentOf {V : Type*} (G : SimpleGraph V) (W : Set V) (x : V) : Set V := ⋃ n, ball G W {x} n

/-- **Lemma 3.2(b) for the component `K` of `x`**, as Section 4.1 uses it. A perfect matching of `G ↾ W`
restricts to `K`. The lemma for `K` gives the pairs `Q ⊆ K`. The other components keep their old margin,
so removing `Q` leaves the margin `e / (1 + |Q|)` in all of `G ↾ W`. -/
theorem exists_pattern {V : Type*} {G : SimpleGraph V} {W : Set V} {e : ℝ} (he : 0 < e)
    (hT : TutteMargin G W e) {m : V → V} (hm : IsMatchingOn G W m) {x : V} (hx : x ∈ W) :
    ∃ Q : Finset V, x ∈ Q ∧ (∀ q ∈ Q, q ∈ componentOf G W x) ∧ (∀ q ∈ Q, q ∈ W) ∧
      (∀ q ∈ Q, m q ∈ Q) ∧ (Q.card : ℝ) ≤ 2 / e ∧
      TutteMargin G (W \ (Q : Set V)) (e / (1 + Q.card)) := by
  classical
  let K : Set V := componentOf G W x
  have hKW : ∀ y ∈ K, y ∈ W := by
    have h : ∀ n, ∀ y ∈ ball G W {x} n, y ∈ W := by
      intro n
      induction n with
      | zero =>
        intro y hy
        rw [show y = x from hy]
        exact hx
      | succ n ih => exact fun y hy => hy.elim (ih y) fun h => h.1
    intro y hy
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hy
    exact h n y hn
  have hcl : ∀ y ∈ K, ∀ z ∈ W, G.Adj y z → z ∈ K := by
    intro y hy z hz hyz
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hy
    exact Set.mem_iUnion.2 ⟨n + 1, ball_succ_of_adj hn hz hyz⟩
  -- the margin and the matching of `K`
  have hTK : TutteMargin G K e := fun S C hS hC =>
    hT S C (fun y hy => hKW y (hS y hy)) fun c hc =>
      { odd := (hC c hc).odd
        sub := fun y hy => hKW y ((hC c hc).sub y hy)
        disj := (hC c hc).disj
        conn := (hC c hc).conn
        closed := fun y hy z hz hyz =>
          (hC c hc).closed y hy z (hcl y ((hC c hc).sub y hy) z hz hyz) hyz }
  have hmK : IsMatchingOn G K m :=
    { mem := fun y hy => hcl y hy _ (hm.mem y (hKW y hy)) (hm.adj y (hKW y hy))
      adj := fun y hy => hm.adj y (hKW y hy)
      invol := fun y hy => hm.invol y (hKW y hy) }
  obtain ⟨Q, hxQ, hQK, hQm, hQc, hQT⟩ :=
    exists_bounded_pairs he hTK hmK (Set.mem_iUnion.2 ⟨0, rfl⟩ : x ∈ K)
  refine ⟨Q, hxQ, hQK, fun q hq => hKW q (hQK q hq), hQm, hQc, ?_⟩
  -- a test splits into a part in `K` and a part in the other components
  intro S C hS hC
  have hside : ∀ c ∈ C, ¬(∀ y ∈ c, y ∈ K) → ∀ y ∈ c, y ∉ K := by
    intro c hc h y hy hyK
    exact h ((hC c hc).induct (p := (· ∈ K)) hy hyK
      fun u _ z hz huz huK => hcl u huK z ((hC c hc).sub z hz).1 huz)
  have h1 := hQT (S.filter (· ∈ K)) (C.filter fun c => ∀ y ∈ c, y ∈ K)
    (fun y hy => ⟨(Finset.mem_filter.1 hy).2, (hS y (Finset.mem_filter.1 hy).1).2⟩) (fun c hc => by
      obtain ⟨hc, hcK⟩ := Finset.mem_filter.1 hc
      have h := hC c hc
      exact
        { odd := h.odd
          sub := fun y hy => ⟨hcK y hy, (h.sub y hy).2⟩
          disj := fun y hy hyS => h.disj y hy (Finset.mem_filter.1 hyS).1
          conn := h.conn
          closed := fun y hy z hz hyz => (h.closed y hy z ⟨hKW z hz.1, hz.2⟩ hyz).imp_right
            fun hzS => Finset.mem_filter.2 ⟨hzS, hz.1⟩ })
  have h2 := hT (S.filter (· ∉ K)) (C.filter fun c => ¬∀ y ∈ c, y ∈ K)
    (fun y hy => (hS y (Finset.mem_filter.1 hy).1).1) (fun c hc => by
      obtain ⟨hc, hcK⟩ := Finset.mem_filter.1 hc
      have h := hC c hc
      have hout := hside c hc hcK
      exact
        { odd := h.odd
          sub := fun y hy => (h.sub y hy).1
          disj := fun y hy hyS => h.disj y hy (Finset.mem_filter.1 hyS).1
          conn := h.conn
          closed := fun y hy z hz hyz => by
            have hzK : z ∉ K := fun hzK => hout y hy (hcl z hzK y (h.sub y hy).1 hyz.symm)
            exact (h.closed y hy z ⟨hz, fun hzQ => hzK (hQK z hzQ)⟩ hyz).imp_right
              fun hzS => Finset.mem_filter.2 ⟨hzS, hzK⟩ })
  have hS' : ((S.filter (· ∈ K)).card : ℝ) + (S.filter (· ∉ K)).card = S.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S) (· ∈ K)
  have hC' : ((C.filter fun c => ∀ y ∈ c, y ∈ K).card : ℝ) + (C.filter fun c => ¬∀ y ∈ c, y ∈ K).card =
      C.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := C) fun c => ∀ y ∈ c, y ∈ K
  have hsum := Finset.sum_filter_add_sum_filter_not C (fun c => ∀ y ∈ c, y ∈ K) fun c => (c.card : ℝ)
  have hle : e / (1 + (Q.card : ℝ)) ≤ e :=
    div_le_self he.le (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have h3 := (mul_le_mul_of_nonneg_right hle (by positivity :
    (0 : ℝ) ≤ (S.filter (· ∉ K)).card + ∑ c ∈ C with ¬∀ y ∈ c, y ∈ K, (c.card : ℝ))).trans h2
  rw [← hS', ← hC', ← hsum]
  linarith

variable {V σ : Type*} [TopologicalSpace V]

/-- A clopen matching on `Z`: a locally constant choice of present labels, with inverse choices at
the two ends of each pair. -/
structure IsClopenMatching (L : Labels V σ) (Z : Set V) (c : V → σ) : Prop where
  dom : ∀ u ∈ Z, u ∈ L.dom (c u)
  mem : ∀ u ∈ Z, L.act (c u) u ∈ Z
  inv : ∀ u ∈ Z, c (L.act (c u) u) = L.inv (c u)
  loc : ∀ u ∈ Z, ∀ᶠ u' in 𝓝 u, u' ∈ Z ∧ c u' = c u

/-- **Sections 4.1 and 4.2, for a given pattern.** Let `Q` be a finite set of whole pairs of a perfect
matching of `H = G ↾ W`, such that `H - Q` keeps some margin. Then there are rays that leave `Q`. For
every `x ∈ Q` and every depth `k` there is a clopen neighborhood `U` of `x` such that every clopen
`P ⊆ U` lies in a clopen union `gone Q A` of copies of parts of the pattern. This union has a clopen
matching, is reached from `P` by paths with fewer than `|Q|` steps, and is closed against the rays up to depth `k`.
Near a vertex `a` of the pattern the lists of labels are those of `a`, and the same labels lead to `W`. -/
theorem exists_removal_of_pattern (L : Labels V σ) [T2Space V]
    (hbase : ∀ (x : V) (U : Set V), IsOpen U → x ∈ U → ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ U)
    {W : Set V} (hW : IsClopen W) {e : ℝ} (he : 0 < e) (hT : TutteMargin L.graph W e) {m : V → V}
    (hm : IsMatchingOn L.graph W m) {Q : Finset V} (hQW : ∀ q ∈ Q, q ∈ W) (hQm : ∀ q ∈ Q, m q ∈ Q)
    {e' : ℝ} (he' : 0 < e') (hQT : TutteMargin L.graph (W \ (Q : Set V)) e') {x : V} (hxQ : x ∈ Q) :
    ∃ ray : V → ℕ → V, (∀ v ∈ W, IsRay L.graph m W v (ray v)) ∧
      ∀ k : ℕ, ∃ U, IsClopen U ∧ x ∈ U ∧ U ⊆ W ∧ ∀ P, IsClopen P → P ⊆ U →
        ∃ (N : ℕ → V → Set V) (lam : V → V → V → V) (A : V → Set V),
          Removed L.graph W m Q ray k N lam A ∧
          (∀ a, ∀ z ∈ N 0 a, ∀ s, z ∈ L.dom s ↔ a ∈ L.dom s) ∧
          (∀ a, ∀ z ∈ N 0 a, ∀ s, a ∈ L.dom s → (L.act s z ∈ W ↔ L.act s a ∈ W)) ∧
          IsClopen (gone Q A) ∧ P ⊆ gone Q A ∧ gone Q A ⊆ ball L.graph W P (Q.card - 1) ∧
          ∃ c, IsClopenMatching L (gone Q A) c ∧ (c '' gone Q A).Finite := by
  classical
  have hlf : ∀ a ∈ W, {b | b ∈ W ∧ L.graph.Adj a b}.Finite := fun a _ => L.locFinite W a
  haveI : Nonempty σ := by
    obtain ⟨s, _⟩ := hm.adj x (hQW x hxQ)
    exact ⟨s⟩
  have hrayW := exists_rays he hT hlf hm
  have hmQ : IsMatchingOn L.graph (W \ (Q : Set V)) m :=
    hm.diff (fun q hq => Finset.mem_coe.2 (hQm q (Finset.mem_coe.1 hq)))
  have hrayQ : ∀ v ∈ W, v ∉ Q → ∃ ρ, IsRay L.graph m (W \ (Q : Set V)) v ρ := fun v hv hvQ =>
    exists_rays he' hQT
      (fun a ha => (hlf a ha.1).subset (by rintro b ⟨hb, h⟩; exact ⟨hb.1, h⟩)) hmQ v
      ⟨hv, fun h => hvQ (Finset.mem_coe.1 h)⟩
  -- the ears of the pattern
  obtain ⟨X, M, hMQ, hX, hXm, hXray, hXA⟩ := escape hm hQW hQm hrayW hrayQ
  have hM : M ≤ Q.card := by rwa [Finset.card_empty, Nat.add_zero] at hMQ
  have hXray' : ∀ v, ∃ ρ : ℕ → V, v ∈ W → IsRay L.graph m W v ρ ∧
      (∀ n, ρ n ∉ Q → ρ (n + 1) ∉ Q) ∧
      ∀ n, ρ n ∈ Q → ρ (n + 1) ∈ Q → X (ρ n) (ρ (n + 1)) := by
    intro v
    by_cases hv : v ∈ W
    · obtain ⟨ρ, h1, _, h3, h4⟩ := hXray v hv (Finset.notMem_empty v)
      exact ⟨ρ, fun _ => ⟨h1, h3, h4⟩⟩
    · exact ⟨fun _ => v, fun h => absurd h hv⟩
  choose ray hray using hXray'
  -- one label for each edge, fixed for the rest of the proof
  obtain ⟨lab, hlab⟩ := L.exists_lab
  refine ⟨ray, fun v hv => (hray v hv).1, fun k => ?_⟩
  -- the neighborhoods, with room for `k + |Q|` steps
  obtain ⟨N, hN, hNc, hNlab, hNmem, hNW⟩ := L.exists_lift hbase hlab hW hQW (k + Q.card)
  refine ⟨N (k + Q.card) x, hNc _ _,
    hNmem (k + Q.card) 0 (by omega) x (Finset.mem_coe.2 hxQ), hN.sub _ _, fun P hP hPU => ?_⟩
  let B : V → Set V := fun q => if q = x then P else ∅
  have hBU : ⋃ q, B q = P := by
    ext z
    simp only [B, Set.mem_iUnion]
    constructor
    · rintro ⟨q, hq⟩
      by_cases h : q = x
      · rwa [if_pos h] at hq
      · rw [if_neg h] at hq
        exact hq.elim
    · intro hz
      exact ⟨x, by rwa [if_pos rfl]⟩
  obtain ⟨A, hA, hAcl⟩ := hXA N _ hN k B (by
    intro q hq _
    by_cases h : q = x
    · subst h
      simp only [B, if_true]
      exact ⟨hP, hPU.trans (hN.mono (by omega) _)⟩
    · simp only [B, if_neg h]
      exact ⟨isClopen_empty, Set.empty_subset _⟩)
  have hA' : ∀ q ∈ Q, IsClopen (A q) ∧ B q ⊆ A q ∧ A q ⊆ N k q ∧
      ∃ r < M, A q ⊆ ball L.graph W P r := fun q hq => by
    have h := hA q hq (Finset.notMem_empty q)
    rwa [hBU] at h
  have hAN0 : ∀ q ∈ Q, ∀ u ∈ A q, u ∈ N 0 q := fun q hq u hu =>
    hN.mono (Nat.zero_le _) _ ((hA' q hq).2.2.1 hu)
  have hH : Removed L.graph W m Q ray k N (fun a b z => L.act (lab a b) z) A :=
    { isLift := hN
      inW := hQW
      deep := fun q hq => (hA' q hq).2.2.1
      rays := fun v hv => (hray v hv).1
      tail := fun v hv => (hray v hv).2.1
      closed := fun v hv n h1 h2 => hAcl _ _ ((hray v hv).2.2 n h1 h2) }
  have hdisj : ∀ q ∈ Q, ∀ q' ∈ Q, ∀ u, u ∈ A q → u ∈ A q' → q = q' :=
    fun q hq q' hq' u hu hu' => hN.disj _ _ u (hAN0 q hq u hu) (hAN0 q' hq' u hu')
  have hgone : gone Q A = ⋃ q ∈ Q, A q := by
    ext z
    simp [gone]
  refine ⟨N, _, A, hH, hNlab, hNW, ?_, ?_, ?_, ?_⟩
  · rw [hgone]
    exact isClopen_biUnion_finset fun q hq => (hA' q hq).1
  · intro z hz
    refine ⟨x, hxQ, (hA' x hxQ).2.1 ?_⟩
    simp only [B, if_true]
    exact hz
  · rintro z ⟨q, hq, hz⟩
    obtain ⟨r, hr, h⟩ := (hA' q hq).2.2.2
    exact ball_mono (by omega) (h hz)
  · let c : V → σ := fun u =>
      if h : ∃ q ∈ Q, u ∈ A q then lab h.choose (m h.choose) else Classical.arbitrary σ
    have hc : ∀ q ∈ Q, ∀ u ∈ A q, c u = lab q (m q) := by
      intro q hq u hu
      have h : ∃ q ∈ Q, u ∈ A q := ⟨q, hq, hu⟩
      have e : h.choose = q := hdisj _ h.choose_spec.1 q hq u h.choose_spec.2 hu
      simp only [c, dif_pos h, e]
    have hpart : ∀ q ∈ Q, ∀ u ∈ A q, L.act (lab q (m q)) u ∈ A (m q) := by
      intro q hq u hu
      have h1 := hAcl (m q) (m (m q)) (hXm (m q) (hQm q hq) (Finset.notMem_empty _))
      rw [hm.invol q (hQW q hq)] at h1
      exact h1 ⟨u, hu, rfl⟩
    refine ⟨c, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rintro u ⟨q, hq, hu⟩
      rw [hc q hq u hu]
      exact (hNlab q u (hAN0 q hq u hu) _).2 (hlab q (m q) (hm.adj q (hQW q hq))).1
    · rintro u ⟨q, hq, hu⟩
      rw [hc q hq u hu]
      exact ⟨m q, hQm q hq, hpart q hq u hu⟩
    · rintro u ⟨q, hq, hu⟩
      rw [hc q hq u hu, hc (m q) (hQm q hq) _ (hpart q hq u hu), hm.invol q (hQW q hq)]
      exact (hlab q (m q) (hm.adj q (hQW q hq))).2.2
    · rintro u ⟨q, hq, hu⟩
      filter_upwards [(hA' q hq).1.2.mem_nhds hu] with u' hu'
      exact ⟨⟨q, hq, hu'⟩, by rw [hc q hq u hu, hc q hq u' hu']⟩
    · refine (Q.finite_toSet.image (fun q => lab q (m q))).subset ?_
      rintro _ ⟨u, ⟨q, hq, hu⟩, rfl⟩
      exact ⟨q, Finset.mem_coe.2 hq, (hc q hq u hu).symm⟩

/-- **Sections 4.1 and 4.2.** Around each `x ∈ W` there is a finite pattern `Q` of at most `2 / e`
vertices in the component of `x`, with rays that leave it. For every depth `k` there is a clopen
neighborhood `U` of `x` such that every clopen `P ⊆ U` lies in a clopen union `gone Q A` of copies of parts
of the pattern. This union has a clopen matching, stays within distance `2 / e` of `P`, and is closed
against the rays up to depth `k`. -/
theorem exists_removal (L : Labels V σ) [T2Space V]
    (hbase : ∀ (x : V) (U : Set V), IsOpen U → x ∈ U → ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ U)
    {W : Set V} (hW : IsClopen W) {e : ℝ} (he : 0 < e) (hT : TutteMargin L.graph W e) {x : V}
    (hx : x ∈ W) :
    ∃ (m : V → V) (Q : Finset V) (ray : V → ℕ → V), IsMatchingOn L.graph W m ∧ x ∈ Q ∧
      (∀ q ∈ Q, q ∈ W) ∧ (∀ q ∈ Q, m q ∈ Q) ∧ (Q.card : ℝ) ≤ 2 / e ∧
      TutteMargin L.graph (W \ (Q : Set V)) (e / (1 + Q.card)) ∧
      (∀ v ∈ W, IsRay L.graph m W v (ray v)) ∧
      ∀ k : ℕ, ∃ U, IsClopen U ∧ x ∈ U ∧ U ⊆ W ∧ ∀ P, IsClopen P → P ⊆ U →
        ∃ (N : ℕ → V → Set V) (lam : V → V → V → V) (A : V → Set V),
          Removed L.graph W m Q ray k N lam A ∧
          (∀ a, ∀ z ∈ N 0 a, ∀ s, z ∈ L.dom s ↔ a ∈ L.dom s) ∧
          IsClopen (gone Q A) ∧ P ⊆ gone Q A ∧ gone Q A ⊆ ball L.graph W P ⌊2 / e⌋₊ ∧
          ∃ c, IsClopenMatching L (gone Q A) c ∧ (c '' gone Q A).Finite := by
  obtain ⟨m, hm⟩ := exists_matching_of_tutte (fun a _ => L.locFinite W a) (hT.tutte he.le)
  obtain ⟨Q, hxQ, _, hQW, hQm, hQc, hQT⟩ := exists_pattern he hT hm hx
  obtain ⟨ray, hray, hrem⟩ :=
    exists_removal_of_pattern L hbase hW he hT hm hQW hQm (by positivity) hQT hxQ
  refine ⟨m, Q, ray, hm, hxQ, hQW, hQm, hQc, hQT, hray, fun k => ?_⟩
  obtain ⟨U, hU, hxU, hUW, h⟩ := hrem k
  refine ⟨U, hU, hxU, hUW, fun P hP hPU => ?_⟩
  obtain ⟨N, lam, A, h1, h2, _, h3, h4, h5, h6⟩ := h P hP hPU
  exact ⟨N, lam, A, h1, h2, h3, h4,
    h5.trans (ball_mono ((Nat.sub_le _ _).trans (Nat.le_floor hQc))), h6⟩

/-- A point has at most as many neighbors as there are labels on its list. -/
theorem Labels.ncard_adj_le (L : Labels V σ) (W : Set V) {z a : V}
    (h : ∀ s, z ∈ L.dom s ↔ a ∈ L.dom s) :
    {b | b ∈ W ∧ L.graph.Adj z b}.ncard ≤ {s | a ∈ L.dom s}.ncard := by
  have h1 : {b | b ∈ W ∧ L.graph.Adj z b} ⊆ (fun s => L.act s z) '' {s | a ∈ L.dom s} := by
    rintro b ⟨_, s, hs, rfl⟩
    exact ⟨s, (h s).1 hs, rfl⟩
  exact (Set.ncard_le_ncard h1 ((L.finite a).image _)).trans (Set.ncard_image_le (L.finite a))

/-- **Lemma 4.1 (local removal).** Each `x ∈ W` has a clopen neighborhood `U`, a radius `M` and a
margin `δ`, all chosen before `P`, such that every clopen `P ⊆ U` lies in a clopen set `Z` within
distance `M` of `P` that has a clopen perfect matching with finitely many labels and leaves margin
`δ`. -/
theorem local_removal (L : Labels V σ) [T2Space V]
    (hbase : ∀ (x : V) (U : Set V), IsOpen U → x ∈ U → ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ U)
    {W : Set V} (hW : IsClopen W) {e : ℝ} (he : 0 < e) (hT : TutteMargin L.graph W e) {x : V}
    (hx : x ∈ W) :
    ∃ U, IsClopen U ∧ x ∈ U ∧ U ⊆ W ∧ ∃ (M : ℕ) (δ : ℝ), 0 < δ ∧ δ ≤ e ∧
      ∀ P, IsClopen P → P ⊆ U → ∃ Z, IsClopen Z ∧ P ⊆ Z ∧ Z ⊆ ball L.graph W P M ∧
        (∃ c, IsClopenMatching L Z c ∧ (c '' Z).Finite) ∧ TutteMargin L.graph (W \ Z) δ := by
  classical
  have hlf : ∀ a ∈ W, {b | b ∈ W ∧ L.graph.Adj a b}.Finite := fun a _ => L.locFinite W a
  obtain ⟨m, Q, ray, hm, _, hQW, _, _, _, hray, hrem⟩ := exists_removal L hbase hW he hT hx
  have hfin := ball_finite hlf Q.finite_toSet (fun q hq => hQW q (Finset.mem_coe.1 hq))
  -- the depth and the new margin, then the neighborhood
  let D : ℕ := (hfin 1).1.toFinset.sup (fun a => {s | a ∈ L.dom s}.ncard)
  obtain ⟨k, δ, hδ0, hδe, hmargin⟩ := margin_after_removal he hT hm hlf hQW hray D
  obtain ⟨U, hU, hxU, hUW, h⟩ := hrem k
  refine ⟨U, hU, hxU, hUW, ⌊2 / e⌋₊, δ, hδ0, hδe, fun P hP hPU => ?_⟩
  obtain ⟨N, lam, A, hH, hNlab, hZ, hPZ, hZP, hc⟩ := h P hP hPU
  refine ⟨gone Q A, hZ, hPZ, hZP, hc, hmargin N lam A hH fun a ha z hz => ?_⟩
  exact (L.ncard_adj_le W (hNlab a z (hH.isLift.mono (Nat.zero_le _) _ hz))).trans
    (Finset.le_sup (f := fun a => {s | a ∈ L.dom s}.ncard) ((hfin 1).1.mem_toFinset.2 ha))

end Paper1
