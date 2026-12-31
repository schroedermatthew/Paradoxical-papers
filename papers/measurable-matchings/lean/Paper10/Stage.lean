import Paper10.Borel
import Paper10.Clusters

/-!
# Paper 10: the search from all unmatched points and its clusters (Section 5)

`Stage R G m n l φ` collects the assumptions of Section 5: `G` is a locally finite Borel graph, `m` is a measurable matching, and with
`τ = 2l + 1` no augmenting path has length at most `2(n + τ) - 1`. The function `φ` gives the Borel order of the space.

The points of `roots` are the tails at time `n` that do not become double in the next `τ` steps. This is the set `S` of the paper.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The assumptions of Section 5 on the graph, the matching and the time `n`. -/
structure Stage (R : MPRel μ) (G : SimpleGraph X) (m : X → X) (n l : ℕ) (φ : X → ℝ) : Prop where
  graph : R.IsGraph G
  matching : IsMatching G m
  measurable : Measurable m
  free : Disjoint {x | m x = x} (Od G m univ (n + (2 * l + 1)))
  inj : Injective φ
  measurable_order : Measurable φ

section

variable (G : SimpleGraph X) (m : X → X) (n l : ℕ) (φ : X → ℝ)

/-- The set `S` of the tails that do not become double in the next `2l + 1` steps. -/
def roots : Set X := Tail G m univ n \ Od G m univ (n + (2 * l + 1))

/-- The cluster `C_k(x)`. -/
def clus (k : ℕ) (x : X) : Set X := cluster G m (roots G m n l) (Dbl G m univ n) φ k x

/-- The set `X_n` of all points reached at time `n`. -/
def reached : Set X := Ev G m univ n ∪ Od G m univ n

/-- The union of the clusters at time `k`. -/
def allC (k : ℕ) : Set X := {v | ∃ x, v ∈ clus G m n l φ k x}

/-- The union of the sets `T_k(x)`. -/
def allT (k : ℕ) : Set X := {v | ∃ x, v ∈ Tail G m (clus G m n l φ l x) k}

/-- The union of the sets `H_k(x)`. -/
def allH (k : ℕ) : Set X := {v | ∃ x, v ∈ Head G m (clus G m n l φ l x) k}

/-- The union of the sets `B_k(x)`. -/
def allB (k : ℕ) : Set X := {v | ∃ x, v ∈ Dbl G m (clus G m n l φ l x) k}

/-- The set `𝒩_k` of Section 5. -/
def newSet (k : ℕ) : Set X := (reached G m (n + 1) \ reached G m n) ∪ (Tail G m univ n \ roots G m n l) ∪
  (allC G m n l φ (k + 1) \ allC G m n l φ k)

end

variable {G : SimpleGraph X} {m : X → X} {n l k k' : ℕ} {φ : X → ℝ} {x x' v w : X}

/-- An even alternating path from an unmatched point can be continued along an edge to a point that does not lie on it. -/
theorem mem_od_of_path (hm : IsMatching G m) {p : ℕ → X} {a : ℕ} (hu : p 0 ∈ Free m univ) (hp : Alt G m univ 0 p a) (ha : Even a)
    (han : a ≤ 2 * n) (hwv : G.Adj (p a) v) (hoff : ∀ i ≤ a, p i ≠ v) : v ∈ Od G m univ (n + 1) := by
  have hout : m (p a) ≠ v := by
    intro h
    rcases Nat.eq_zero_or_pos a with rfl | h0
    · exact hwv.ne ((hu.2 (mem_univ _)).symm.trans h)
    · exact hoff (a - 1) (by omega) (by rw [← hp.last_even hm h0 ha, h])
  refine ⟨a + 1, ha.add_one, by omega, p 0, hu, ?_⟩
  exact hp.glue_fwd (L := {p a, v}) (v := v) (a := 1) (reach_one (by simp) (by simp) hwv hout) (subset_univ _) ha
    (by
      rintro j hj (h | h)
      · exact hp.ne_of_lt hj le_rfl h
      · exact hoff j hj.le h)

/-- If a point of `E_n` has a neighbor outside `X_n`, then this neighbor belongs to `O_{n+1}`. -/
theorem mem_od_of_adj (hm : IsMatching G m) (hw : w ∈ Ev G m univ n) (hwv : G.Adj w v) (hv : v ∉ reached G m n) :
    v ∈ Od G m univ (n + 1) := by
  obtain ⟨a, ha, han, u, hu, p, hp, rfl, rfl⟩ := hw
  refine mem_od_of_path hm hu hp ha han hwv ?_
  rintro i hi rfl
  refine hv ?_
  rcases Nat.even_or_odd i with h | h
  · exact .inl ⟨i, h, by omega, p 0, hu, p, hp.take hi, rfl, rfl⟩
  · refine .inr ⟨i, h, ?_, p 0, hu, p, hp.take hi, rfl, rfl⟩
    rw [Nat.odd_iff] at h; rw [Nat.even_iff] at ha; omega

namespace Stage

variable {R : MPRel μ} (St : Stage R G m n l φ)
include St

theorem free_le (h : k ≤ n + (2 * l + 1)) : Disjoint (Free m univ) (Od G m univ k) := by
  rw [free_univ]; exact St.free.mono_right (od_mono h)

/-- The double vertices are closed under partners, and none of them is unmatched. -/
theorem dbl_closed : ∀ v ∈ Dbl G m univ n, m v ∈ Dbl G m univ n ∧ m v ≠ v := fun _ h =>
  partner_mem_dbl (St.free_le (by omega)) St.matching h

theorem disjoint_roots : Disjoint (roots G m n l) (Dbl G m univ n) :=
  Set.disjoint_left.2 fun _ h h' => h.1.2 h'.2

/-- All unmatched points belong to `S`. -/
theorem unmatched_subset : {x | m x = x} ⊆ roots G m n l := fun x hx => by
  have h1 : x ∈ Free m univ := by rw [free_univ]; exact hx
  exact ⟨⟨free_subset_ev h1, fun h => Set.disjoint_left.1 (St.free_le (by omega)) h1 h⟩, fun h => Set.disjoint_left.1 St.free hx h⟩

/-- The partner of a tail is a head if it exists. -/
theorem partner_root (hx : x ∈ roots G m n l) (h : m x ∈ roots G m n l) : m x = x := by
  by_contra hne
  exact partner_ne_of_tail St.matching hx.1 h.1.1 (Ne.symm hne) rfl

theorem free_clus (hx : x ∈ roots G m n l) : Free m (clus G m n l φ k x) = {x} :=
  free_cluster St.matching St.dbl_closed St.disjoint_roots hx

theorem clus_unique (h : v ∈ clus G m n l φ k x) (h' : v ∈ clus G m n l φ k x') : x = x' := cluster_unique St.inj h h'

theorem mem_root (h : v ∈ clus G m n l φ k x) : x ∈ roots G m n l := mem_root_of_mem h

theorem clus_mono (h : k ≤ k') : clus G m n l φ k x ⊆ clus G m n l φ k' x := cluster_mono h

theorem clus_partner (h : v ∈ clus G m n l φ k x) (hv : v ≠ x) : v ∈ Dbl G m univ n ∧ m v ∈ clus G m n l φ k x :=
  cluster_partner St.matching St.dbl_closed St.disjoint_roots h hv

/-- Formula (11). -/
theorem clus_eq (hx : x ∈ roots G m n l) (hk : k ≤ l) :
    clus G m n l φ k x = Tail G m (clus G m n l φ l x) k ∪ Head G m (clus G m n l φ l x) k ∪ Dbl G m (clus G m n l φ l x) k := by
  rw [clus, cluster_eq St.matching St.dbl_closed St.disjoint_roots St.inj St.graph.finite hx hk]
  ext v
  simp only [Tail, Head, Dbl, clus, mem_union, mem_sdiff, mem_inter_iff]
  tauto

/-- Formula (11) for the even places. -/
theorem ev_clus (hx : x ∈ roots G m n l) (hk : k ≤ l) :
    Ev G m (clus G m n l φ k x) k = Ev G m (clus G m n l φ l x) k :=
  ev_cluster St.matching St.dbl_closed St.disjoint_roots St.inj St.graph.finite hx hk

/-- Formula (10): every odd alternating path between different points of `S` has length at least `4l + 3`. -/
theorem long_path (hx : x ∈ roots G m n l) (hx' : x' ∈ roots G m n l) {a : ℕ} (ha : Odd a)
    (h : Reach G m univ a x x') : 4 * l + 3 ≤ a := by
  by_contra hcon
  obtain ⟨b, hb, hbn, u, hu, h1⟩ := hx.1.1
  obtain ⟨c, hc, hcle, h2 | h2⟩ := lemma4 St.matching hu hb ha h1 h
  · exact hx.2 ⟨c, hc, by rw [Nat.odd_iff] at hc ha; omega, u, hu, h2⟩
  · exact hx'.2 ⟨c, hc, by rw [Nat.odd_iff] at hc ha; omega, u, hu, h2⟩

/-- Formula (12): no edge joins the even places of two different clusters. -/
theorem no_edge (hk : k ≤ l) (hne : x ≠ x') (hv : v ∈ Ev G m (clus G m n l φ k x) k) (hw : w ∈ Ev G m (clus G m n l φ k x') k) :
    ¬G.Adj v w :=
  no_edge_between St.matching St.dbl_closed St.disjoint_roots (fun _ h h' => St.partner_root h h')
    (fun _ h _ h' _ _ ha hr => St.long_path h h' ha hr) St.inj hk (St.mem_root (ev_subset hv)) (St.mem_root (ev_subset hw)) hne hv hw

/-- The points of the clusters are reached by even paths at time `n`. -/
theorem clus_subset_ev : clus G m n l φ k x ⊆ Ev G m univ n := fun v hv => by
  by_cases h : v = x
  · exact h ▸ (St.mem_root hv).1.1
  · exact (St.clus_partner hv h).1.1

/-- Formula (15): the neighbors of an even place of a cluster outside this cluster. -/
theorem adj_even_place (hk : k < l) (hw : w ∈ Ev G m (clus G m n l φ k x) k) (hwv : G.Adj w v) (hv : v ∉ clus G m n l φ k x) :
    v ∈ Head G m univ n ∪ allH G m n l φ k ∪ newSet G m n l φ k := by
  by_cases hvX : v ∈ reached G m n
  swap
  · exact .inr (.inl (.inl ⟨.inr (mem_od_of_adj St.matching (St.clus_subset_ev (ev_subset hw)) hwv hvX), hvX⟩))
  by_cases hvH : v ∈ Head G m univ n
  · exact .inl (.inl hvH)
  by_cases hvT : v ∈ Tail G m univ n \ roots G m n l
  · exact .inr (.inl (.inr hvT))
  -- there remain the points of `S` and the double vertices
  have hvSB : v ∈ roots G m n l ∨ v ∈ Dbl G m univ n := by
    by_cases h1 : v ∈ Od G m univ n
    · exact .inr ⟨by_contra fun h2 => hvH ⟨h1, h2⟩, h1⟩
    · exact .inl (by_contra fun h2 => hvT ⟨⟨hvX.resolve_right h1, h1⟩, h2⟩)
  by_cases hvC : ∃ x', v ∈ clus G m n l φ k x'
  · obtain ⟨x', hx'⟩ := hvC
    have hne : x ≠ x' := fun h => hv (h ▸ hx')
    refine .inl (.inr ⟨x', ?_⟩)
    have h1 : v ∉ Ev G m (clus G m n l φ l x') k := fun h => by
      rw [← St.ev_clus (St.mem_root hx') hk.le] at h
      exact St.no_edge hk.le hne hw h hwv
    rw [St.clus_eq (St.mem_root hx') hk.le] at hx'
    rcases hx' with (h | h) | h
    · exact absurd h.1 h1
    · exact h
    · exact absurd h.1 h1
  · push Not at hvC
    have hvB : v ∈ Dbl G m univ n := hvSB.resolve_left fun h => hvC v (self_mem_cluster h)
    refine .inr (.inr ⟨?_, fun ⟨x', h⟩ => hvC x' h⟩)
    have hel : Eligible G m (Dbl G m univ n) (cluster G m (roots G m n l) (Dbl G m univ n) φ k) k x v :=
      ⟨hvB, hvC, w, hw, .inl hwv⟩
    obtain ⟨x₀, h1, h2⟩ := exists_least St.matching St.dbl_closed St.disjoint_roots St.graph.finite hel
    exact ⟨x₀, .inr ⟨h1, h2⟩⟩

end Stage

end Paper10
