import Paper10.StageMeasure
import Paper10.FamilyEdges

/-!
# Paper 10: a tail with its family is an odd component (Section 6.1)

We delete the set `Z` of all points in `H_n`, `ℋ_k`, `𝒩_k` and `W_k = ℬ_{t+1} \ ℬ_k`, where `t = k + s`. A tail `y` of a cluster that
passes the three tests in the proof of Lemma 6 forms together with its family at time `t` a whole component of `G - Z`, and this
component is finite and odd.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*}

variable [MeasurableSpace X] {μ : Measure X} {G : SimpleGraph X} {m : X → X} {n l k s : ℕ} {φ : X → ℝ} {x x' y v w : X}

/-- An alternating path outside `Z` connects its ends in `G - Z`. -/
theorem Alt.reachable_del {K Z : Set X} {p : ℕ → X} {a c : ℕ} (hp : Alt G m K a p c) (hK : ∀ v ∈ K, v ∉ Z) :
    (del G Z).Reachable (p 0) (p c) := by
  induction c with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ c ih => exact (ih (hp.take (Nat.le_succ c))).trans (SimpleGraph.Adj.reachable
      ⟨hp.adj c (Nat.lt_succ_self c), hK _ (hp.mem c (Nat.le_succ c)), hK _ (hp.mem (c + 1) le_rfl)⟩)

section

variable (G : SimpleGraph X) (m : X → X) (n l : ℕ) (φ : X → ℝ) (k s : ℕ)

/-- The set `W_k = ℬ_{t+1} \ ℬ_k` of the vertices that become double in the inner searches between the times `k` and `t + 1`, where
`t = k + s`. -/
def lateDbl : Set X := allB G m n l φ (k + s + 1) \ allB G m n l φ k

/-- The deleted set `Z`. -/
def deleted : Set X := Head G m univ n ∪ allH G m n l φ k ∪ newSet G m n l φ k ∪ lateDbl G m n l φ k s

/-- The set of the pairs of a tail `y` at time `k` in a cluster and a member `v` of its family at time `t = k + s`. -/
def famRel (y v : X) : Prop := ∃ x, y ∈ Tail G m (clus G m n l φ l x) k ∧ v ∈ Family G m (clus G m n l φ l x) (k + s) y

/-- The tails at time `k` that remain tails through time `t + 1`. -/
def stay : Set X := {y | ∃ x, y ∈ Tail G m (clus G m n l φ l x) k ∧ y ∉ Od G m (clus G m n l φ l x) (k + s + 1)}

end

namespace Stage

variable {R : MPRel μ} (St : Stage R G m n l φ)
include St

/-- Two clusters with a common point have the same root. -/
theorem root_unique {F F' : X → Set X} (hF : ∀ x, F x ⊆ clus G m n l φ l x) (hF' : ∀ x, F' x ⊆ clus G m n l φ l x) (h : v ∈ F x)
    (h' : v ∈ F' x') : x = x' := St.clus_unique (hF x h) (hF' x' h')

theorem tail_unique (h : v ∈ Tail G m (clus G m n l φ l x) k) {k' : ℕ} (h' : v ∈ Ev G m (clus G m n l φ l x') k') : x = x' :=
  St.clus_unique (ev_subset h.1) (ev_subset h')

theorem free_big (hx : x ∈ roots G m n l) : Free m (clus G m n l φ l x) = {x} := St.free_clus hx

/-- The members of the family of a tail lie in the same class. -/
theorem famRel_rel (h : famRel G m n l φ k s y v) : R.r y v := by
  obtain ⟨x, h1, h2⟩ := h
  obtain ⟨a, -, -, -, -, h3, -⟩ := isFamily_family.paths v h2
  exact h3.rel St.graph

/-- For a tail in the cluster of `x` the relation `famRel` describes its family. -/
theorem famRel_iff (h : y ∈ Tail G m (clus G m n l φ l x) k) :
    famRel G m n l φ k s y v ↔ v ∈ Family G m (clus G m n l φ l x) (k + s) y :=
  ⟨fun ⟨x', h1, h2⟩ => by rwa [St.tail_unique h h1.1], fun h' => ⟨x, h, h'⟩⟩

/-- A tail at time `k` that does not become double until time `t + 1` is a tail at time `t`. -/
theorem tail_later (h : y ∈ Tail G m (clus G m n l φ l x) k) (h' : y ∉ Od G m (clus G m n l φ l x) (k + s + 1)) :
    y ∈ Tail G m (clus G m n l φ l x) (k + s) :=
  ⟨ev_mono (by omega) h.1, fun h1 => h' (od_mono (by omega) h1)⟩

/-- A double vertex of a cluster at time `t + 1` outside `W_k` was double at time `k`. -/
theorem dbl_of_notMem_late (h : v ∈ Dbl G m (clus G m n l φ l x) (k + s + 1)) (h' : v ∉ lateDbl G m n l φ k s) :
    v ∈ Dbl G m (clus G m n l φ l x) k := by
  have h1 : v ∈ allB G m n l φ k := by_contra fun h1 => h' ⟨⟨x, h⟩, h1⟩
  obtain ⟨x', h2⟩ := h1
  rwa [St.clus_unique (ev_subset h.1) (ev_subset h2.1)]

/-- The two central facts in the proof of Lemma 6. If a tail `y` passes the three tests, then neither `y` nor its family meets the
deleted set, and together they are a component of `G - Z`. -/
theorem comp_eq (hk : k < l) (hy : y ∈ Tail G m (clus G m n l φ l x) k) (hy' : y ∉ Od G m (clus G m n l φ l x) (k + s + 1))
    (hF : (Family G m (clus G m n l φ l x) (k + s) y).encard ≤ s)
    (hW : Disjoint (Family G m (clus G m n l φ l x) (k + s) y) (lateDbl G m n l φ k s)) :
    y ∉ deleted G m n l φ k s ∧
      comp G (deleted G m n l φ k s) y = insert y (Family G m (clus G m n l φ l x) (k + s) y) := by
  have hm := St.matching
  set K := clus G m n l φ l x with hK
  set F := Family G m K (k + s) y with hFdef
  set Z := deleted G m n l φ k s with hZ
  have hx : x ∈ roots G m n l := St.mem_root (ev_subset hy.1)
  have hyt := St.tail_later hy hy'
  have hFt : F ⊆ Dbl G m K (k + s) := family_subset_dbl hm hyt
  -- the family consists of old double vertices
  have hFk : F ⊆ Dbl G m K k := fun v hv =>
    St.dbl_of_notMem_late (dbl_mono (by omega) (hFt hv)) (Set.disjoint_left.1 hW hv)
  have hEv : ∀ u ∈ insert y F, u ∈ Ev G m K k := by
    rintro u (rfl | hu)
    · exact hy.1
    · exact (hFk hu).1
  have hEv' : ∀ u ∈ insert y F, u ∈ Ev G m (clus G m n l φ k x) k := fun u hu => by
    rw [St.ev_clus hx hk.le]; exact hEv u hu
  have huniq : ∀ {u x'}, u ∈ Ev G m K k → u ∈ clus G m n l φ l x' → x = x' := fun h h' => St.clus_unique (ev_subset h) h'
  -- it does not meet the deleted set
  have hnotZ : ∀ u ∈ insert y F, u ∉ Z := by
    intro u hu
    have h1 := hEv u hu
    have h2 : u ∈ Ev G m univ n := St.clus_subset_ev (ev_subset h1)
    have h3 : u ∈ clus G m n l φ k x := ev_subset (hEv' u hu)
    rintro (((h | ⟨x', h⟩) | ((h | h) | h)) | h)
    · exact h.2 h2
    · obtain rfl := huniq h1 (od_subset h.1); exact h.2 h1
    · exact h.2 (.inl h2)
    · by_cases h4 : u = x
      · exact h.2 (h4 ▸ hx)
      · exact h.1.2 (St.clus_partner h3 h4).1.2
    · exact h.2 ⟨x, h3⟩
    · rcases hu with rfl | hu
      · obtain ⟨⟨x', h4⟩, -⟩ := h
        obtain rfl := huniq h1 (ev_subset h4.1)
        exact hy' h4.2
      · exact Set.disjoint_left.1 hW hu h
  -- all neighbors outside are deleted
  have hclosed : ∀ u ∈ insert y F, ∀ z, G.Adj u z → z ∉ Z → z ∈ insert y F := by
    intro u hu z huz hzZ
    by_cases hzC : z ∈ clus G m n l φ k x
    swap
    · exact absurd (.inl (St.adj_even_place hk (hEv' u hu) huz hzC)) hzZ
    rw [St.clus_eq hx hk.le] at hzC
    rcases hzC with (hzT | hzH) | hzB
    · -- another tail
      by_contra hzy
      have hzy' : z ≠ y := fun h => hzy (.inl h)
      have hzO : z ∉ Od G m K (k + s + 1) := fun h => by
        refine hzZ (.inr ⟨⟨x, ev_mono (by omega) hzT.1, h⟩, fun ⟨x', h1⟩ => ?_⟩)
        obtain rfl := huniq hzT.1 (ev_subset h1.1)
        exact hzT.2 h1.2
      have hzt := St.tail_later hzT hzO
      rcases hu with rfl | hu
      · exact (tail_adj hm hyt hzt huz).elim hy' hzO
      · exact Set.disjoint_left.1 (family_disjoint hm hyt hzt hzy'.symm hy' hzO) hu (mem_family_of_adj hm hzt hzO (hFt hu) huz.symm)
    · exact absurd (.inl (.inl (.inr ⟨x, hzH⟩))) hzZ
    · -- an old double vertex
      rcases hu with rfl | hu
      · exact .inr (mem_family_of_adj hm hyt hy' (dbl_mono (by omega) hzB) huz)
      · refine .inr (by_contra fun hzF => ?_)
        exact family_no_edge hm (Nat.le_add_right k s) hy hyt (by rwa [Nat.add_sub_cancel_left]) hu hzB hzF huz
  refine ⟨hnotZ y (mem_insert y F), Subset.antisymm (comp_subset_of_closed (mem_insert y F) hclosed) ?_⟩
  rintro u (rfl | hu)
  · exact mem_comp_self
  · obtain ⟨a, -, -, -, -, ⟨p, hp, h1, h2⟩, -⟩ := isFamily_family.paths u hu
    have := hp.reachable_del hnotZ
    rwa [h1, h2] at this

/-- The component has an odd number of points. -/
theorem odd_insert_family [MeasurableEq X] :
    (insert y (Family G m (clus G m n l φ l x) (k + s) y)).Finite ∧
      Odd (insert y (Family G m (clus G m n l φ l x) (k + s) y)).ncard := by
  have hfin : (Family G m (clus G m n l φ l x) (k + s) y).Finite := finite_family St.graph
  refine ⟨hfin.insert y, ?_⟩
  rw [ncard_insert_of_notMem notMem_family hfin]
  exact (even_ncard_of_invol hfin (fun v hv => (partner_mem_family St.matching hv).1)
    (fun v hv => (partner_mem_family St.matching hv).2) St.matching.invol).add_one

end Stage

end Paper10
