import Paper10.Search
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Preorder.Finite

/-!
# Paper 10: clusters (Section 5)

Every root `x ∈ S` gets an increasing sequence of clusters `cluster k x`. The cluster at time `0` is `{x}`. At time `k + 1` each pair of
partners in `B` that is still free and has a neighbor at an even place `Ev G m (cluster k x) k` of some cluster is added to one such
cluster, the one whose root is the least eligible one in the order given by the injective function `φ`.

In Section 5 the set `B` is the set `B_n` of the double vertices of the first search. Only two of its properties matter here: it is
closed under partners, and it does not meet `S`.
-/

namespace Paper10

open Set Function

variable {X : Type*}

section Finite

variable {G : SimpleGraph X} {m : X → X}

/-- Only finitely many points can be reached from `y` in `l` steps. -/
theorem finite_walk (hfin : ∀ x, (G.neighborSet x).Finite) (l : ℕ) (y : X) :
    ({v | ∃ p : ℕ → X, p 0 = y ∧ p l = v ∧ ∀ i < l, G.Adj (p i) (p (i + 1))} : Set X).Finite := by
  induction l with
  | zero => exact (finite_singleton y).subset (by rintro v ⟨p, h1, h2, -⟩; exact (h2.symm.trans h1 : v = y))
  | succ l ih =>
    refine (ih.biUnion fun v _ => hfin v).subset ?_
    rintro w ⟨p, h1, h2, h3⟩
    exact mem_biUnion (show p l ∈ _ from ⟨p, h1, rfl, fun i hi => h3 i (by omega)⟩) (h2 ▸ h3 l (Nat.lt_succ_self l))

/-- Only finitely many points have an alternating path of bounded length to `v`. -/
theorem finite_reach_to (hfin : ∀ x, (G.neighborSet x).Finite) (l : ℕ) (v : X) :
    ({x | ∃ l' ≤ l, Reach G m univ l' x v} : Set X).Finite := by
  refine ((finite_Iic l).biUnion fun l' _ => finite_walk hfin l' v).subset ?_
  rintro x ⟨l', hl', p, hp, h1, h2⟩
  refine mem_biUnion (mem_Iic.2 hl') ⟨fun i => p (l' - i), by simpa using h2, by simpa using h1, fun i hi => ?_⟩
  have := (hp.adj (l' - (i + 1)) (by omega)).symm
  rwa [show l' - (i + 1) + 1 = l' - i by omega] at this

end Finite

variable (G : SimpleGraph X) (m : X → X) (S B : Set X) (φ : X → ℝ)

/-- The pair of `v` and its partner is free at time `k`, and it has a neighbor at an even place of the cluster of `x`. -/
def Eligible (C : X → Set X) (k : ℕ) (x v : X) : Prop :=
  v ∈ B ∧ (∀ x', v ∉ C x') ∧ ∃ w ∈ Ev G m (C x) k, G.Adj w v ∨ G.Adj w (m v)

/-- The clusters `C_k(x)`. -/
def cluster : ℕ → X → Set X
  | 0 => fun x => {v | x ∈ S ∧ v = x}
  | k + 1 => fun x => cluster k x ∪ {v | Eligible G m B (cluster k) k x v ∧ ∀ x', Eligible G m B (cluster k) k x' v → φ x ≤ φ x'}

variable {G m S B φ} {k k' l t : ℕ} {u v w x x' : X}

theorem mem_cluster_succ : v ∈ cluster G m S B φ (k + 1) x ↔ v ∈ cluster G m S B φ k x ∨
    (Eligible G m B (cluster G m S B φ k) k x v ∧ ∀ x', Eligible G m B (cluster G m S B φ k) k x' v → φ x ≤ φ x') := Iff.rfl

theorem cluster_mono (h : k ≤ k') : cluster G m S B φ k x ⊆ cluster G m S B φ k' x := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans subset_union_left

theorem mem_root_of_mem (h : v ∈ cluster G m S B φ k x) : x ∈ S := by
  induction k generalizing v with
  | zero => exact h.1
  | succ k ih =>
    rcases h with h | ⟨⟨-, -, w, hw, -⟩, -⟩
    · exact ih h
    · exact ih (ev_subset hw)

theorem self_mem_cluster (hx : x ∈ S) : x ∈ cluster G m S B φ k x := cluster_mono (Nat.zero_le k) ⟨hx, rfl⟩

variable (hm : IsMatching G m) (hφ : Injective φ) (hB : ∀ v ∈ B, m v ∈ B ∧ m v ≠ v) (hSB : Disjoint S B)

/-- Different clusters are disjoint. -/
theorem cluster_unique (hφ : Injective φ) (h : v ∈ cluster G m S B φ k x) (h' : v ∈ cluster G m S B φ k x') : x = x' := by
  induction k with
  | zero => exact h.2.symm.trans h'.2
  | succ k ih =>
    rcases h with h | h <;> rcases h' with h' | h'
    · exact ih h h'
    · exact absurd h (h'.1.2.1 x)
    · exact absurd h' (h.1.2.1 x')
    · exact hφ (le_antisymm (h.2 x' h'.1) (h'.2 x h.1))

include hm hB hSB in
/-- The points of a cluster except its root belong to `B`, and the cluster contains their partners. -/
theorem cluster_partner (h : v ∈ cluster G m S B φ k x) (hv : v ≠ x) : v ∈ B ∧ m v ∈ cluster G m S B φ k x := by
  induction k generalizing v x with
  | zero => exact absurd h.2 hv
  | succ k ih =>
    have hfree : ∀ {v}, v ∈ B → (∀ x', v ∉ cluster G m S B φ k x') → ∀ x', m v ∉ cluster G m S B φ k x' := by
      intro v hvB h1 x' h2
      by_cases h3 : m v = x'
      · exact Set.disjoint_left.1 hSB (h3 ▸ mem_root_of_mem h2) (h3 ▸ (hB v hvB).1)
      · exact h1 x' (hm.invol v ▸ (ih h2 h3).2)
    have hpart : ∀ {x' v}, Eligible G m B (cluster G m S B φ k) k x' v → Eligible G m B (cluster G m S B φ k) k x' (m v) := by
      rintro x' v ⟨h1, h2, w, hw, h3⟩
      exact ⟨(hB v h1).1, hfree h1 h2, w, hw, by rw [hm.invol]; exact h3.symm⟩
    rcases h with h | ⟨h1, h2⟩
    · exact ⟨(ih h hv).1, .inl (ih h hv).2⟩
    · exact ⟨h1.1, .inr ⟨hpart h1, fun x' h3 => h2 x' (hm.invol v ▸ hpart h3)⟩⟩

include hm hB hSB in
/-- The root is the only point of its cluster without a partner in the cluster. -/
theorem free_cluster (hx : x ∈ S) : Free m (cluster G m S B φ k x) = {x} := by
  ext v
  simp only [Free, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hv
    obtain ⟨h3, h4⟩ := cluster_partner hm hB hSB h1 hv
    exact (hB v h3).2 (h2 h4)
  · rintro rfl
    refine ⟨self_mem_cluster hx, fun h => by_contra fun h1 => ?_⟩
    have h2 := (cluster_partner hm hB hSB h h1).1
    exact Set.disjoint_left.1 hSB hx (hm.invol v ▸ (hB _ h2).1)

include hm hB hSB in
/-- There are only finitely many eligible roots for a pair, so there is a least one. -/
theorem exists_least (hfin : ∀ x, (G.neighborSet x).Finite) (h : Eligible G m B (cluster G m S B φ k) k x v) :
    ∃ x₀, Eligible G m B (cluster G m S B φ k) k x₀ v ∧ ∀ x', Eligible G m B (cluster G m S B φ k) k x' v → φ x₀ ≤ φ x' := by
  have h1 : {x' | Eligible G m B (cluster G m S B φ k) k x' v}.Finite := by
    have h2 : ∀ z, (⋃ w ∈ G.neighborSet z, {x' | ∃ l ≤ 2 * k, Reach G m univ l x' w}).Finite := fun z =>
      (hfin z).biUnion fun w _ => finite_reach_to hfin (2 * k) w
    refine ((h2 v).union (h2 (m v))).subset ?_
    rintro x' ⟨-, -, w, ⟨l, -, hl, u, hu, hw⟩, h3⟩
    rw [free_cluster hm hB hSB (mem_root_of_mem hu.1), mem_singleton_iff] at hu
    have hux : ∃ l ≤ 2 * k, Reach G m univ l x' w := ⟨l, hl, hu ▸ hw.mono (subset_univ _)⟩
    rcases h3 with h3 | h3
    · exact .inl (mem_biUnion h3.symm hux)
    · exact .inr (mem_biUnion h3.symm hux)
  obtain ⟨x₀, h2, h3⟩ := h1.exists_minimalFor φ _ ⟨x, h⟩
  exact ⟨x₀, h2, fun x' h4 => by
    rcases le_total (φ x₀) (φ x') with h5 | h5
    · exact h5
    · exact h3 h4 h5⟩

include hm hB hSB in
/-- A path that starts at the root of its cluster `cluster l x` and has length at most `2k` does not leave `cluster k x`. This is the
first half of the proof of (11). -/
theorem path_mem_cluster (hφ : Injective φ) (hfin : ∀ x, (G.neighborSet x).Finite) (hx : x ∈ S) (hkl : k ≤ l) {p : ℕ → X} {a : ℕ}
    (ha : a ≤ 2 * k) (hp : Alt G m (cluster G m S B φ l x) 0 p a) (h0 : p 0 = x) : ∀ i ≤ a, p i ∈ cluster G m S B φ k x := by
  induction k generalizing a with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    exact ⟨hx, h0⟩
  | succ k ih =>
    rcases le_or_gt a (2 * k) with h1 | h1
    · exact fun i hi => cluster_mono (Nat.le_succ k) (ih (by omega) h1 hp i hi)
    have h2 := ih (by omega) le_rfl (hp.take h1.le)
    -- the point `p (2k)` is at an even place of the smaller cluster
    have hev : p (2 * k) ∈ Ev G m (cluster G m S B φ k x) k := by
      refine ⟨2 * k, even_two_mul k, le_rfl, x, ?_, p, (hp.take h1.le).mono fun i hi _ => h2 i hi, h0, rfl⟩
      rw [free_cluster hm hB hSB hx]; rfl
    have hadj : G.Adj (p (2 * k)) (p (2 * k + 1)) := hp.adj _ h1
    have hne : p (2 * k + 1) ≠ x := fun h => by
      have := hp.inj _ h1 0 (Nat.zero_le _) (h.trans h0.symm)
      omega
    have hmem : p (2 * k + 1) ∈ cluster G m S B φ (k + 1) x := by
      by_cases h3 : p (2 * k + 1) ∈ cluster G m S B φ k x
      · exact .inl h3
      -- otherwise it is added now, and to no other cluster
      have h4 := hp.mem (2 * k + 1) h1
      have hel : Eligible G m B (cluster G m S B φ k) k x (p (2 * k + 1)) := by
        refine ⟨(cluster_partner hm hB hSB h4 hne).1, fun x' h5 => h3 ?_, _, hev, .inl hadj⟩
        rwa [cluster_unique hφ h4 (cluster_mono (by omega) h5)]
      obtain ⟨x₀, h5, h6⟩ := exists_least hm hB hSB hfin hel
      have h7 : p (2 * k + 1) ∈ cluster G m S B φ (k + 1) x₀ := .inr ⟨h5, h6⟩
      rwa [cluster_unique hφ h4 (cluster_mono hkl h7)]
    intro i hi
    rcases le_or_gt i (2 * k) with h3 | h3
    · exact cluster_mono (Nat.le_succ k) (h2 i h3)
    rcases (show i = 2 * k + 1 ∨ i = 2 * k + 2 by omega) with rfl | rfl
    · exact hmem
    · have h4 : m (p (2 * k + 1)) = p (2 * k + 2) := (hp.alt (2 * k + 1) (by omega)).2 (by rw [Nat.odd_iff]; omega)
      exact h4 ▸ (cluster_partner hm hB hSB hmem hne).2

include hm hB hSB in
/-- Every point of `cluster k x` is the end of an alternating path from `x` inside `cluster k x` of length at most `2k`. This is the
second half of the proof of (11). -/
theorem cluster_subset (hx : x ∈ S) : cluster G m S B φ k x ⊆ Ev G m (cluster G m S B φ k x) k ∪ Od G m (cluster G m S B φ k x) k := by
  have hroot : ∀ {k}, x ∈ Free m (cluster G m S B φ k x) := fun {k} => by rw [free_cluster hm hB hSB hx]; rfl
  induction k with
  | zero =>
    rintro v ⟨-, rfl⟩
    exact .inl (free_subset_ev hroot)
  | succ k ih =>
    rintro v (hv | ⟨⟨h1, h2, w, ⟨l, hl, hlk, u, hu, hw⟩, h3⟩, h4⟩)
    · -- old points
      rcases ih hv with ⟨l, hl, hlk, u, hu, h⟩ | ⟨l, hl, hlk, u, hu, h⟩ <;> rw [free_cluster hm hB hSB hx, mem_singleton_iff] at hu
      · subst hu
        exact .inl ⟨l, hl, by omega, u, hroot, h.mono (cluster_mono (Nat.le_succ k))⟩
      · subst hu
        exact .inr ⟨l, hl, by omega, u, hroot, h.mono (cluster_mono (Nat.le_succ k))⟩
    · rw [free_cluster hm hB hSB hx, mem_singleton_iff] at hu
      subst hu
      have hvC : v ∈ cluster G m S B φ (k + 1) u := .inr ⟨⟨h1, h2, w, ⟨l, hl, hlk, u, hroot, hw⟩, h3⟩, h4⟩
      have hvu : v ≠ u := fun h => h2 u (by rw [h]; exact self_mem_cluster hx)
      have hmv := (cluster_partner hm hB hSB hvC hvu).2
      have hfree : ∀ {z}, z ∈ cluster G m S B φ (k + 1) u → z ≠ u → z ∉ Free m (cluster G m S B φ (k + 1) u) := fun _ h h5 => by
        rw [free_cluster hm hB hSB hx] at h5; exact h h5
      -- a new neighbor of an even place of the old cluster
      have key : ∀ z, G.Adj w z → z ∈ cluster G m S B φ (k + 1) u → (∀ x', z ∉ cluster G m S B φ k x') →
          Reach G m (cluster G m S B φ (k + 1) u) (l + 1) u z := by
        intro z hwz hz h5
        obtain ⟨p, hp, h6, h7⟩ := hw
        have hwm : m w ≠ z := by
          intro h8
          by_cases h9 : w = u
          · rw [h9] at h8
            have h10 := (hroot (k := k + 1)).2 (h8 ▸ hz)
            exact hwz.ne (h9.trans (h10.symm.trans h8))
          · exact h5 u (h8 ▸ (cluster_partner hm hB hSB (h7 ▸ hp.mem l le_rfl) h9).2)
        have h8 : Reach G m ({w, z} : Set X) 1 w z := reach_one (by simp) (by simp) hwz hwm
        obtain ⟨q, hq, h9, h10⟩ := h8
        have hsub : ({w, z} : Set X) ⊆ cluster G m S B φ (k + 1) u := by
          rintro y (rfl | rfl)
          · exact cluster_mono (Nat.le_succ k) (h7 ▸ hp.mem l le_rfl)
          · exact hz
        refine ⟨_, (hp.mono fun _ _ h => cluster_mono (Nat.le_succ k) h).append
          ((hq.mono fun _ _ h => hsub h).phase (by rw [Nat.even_iff] at hl; omega)) (h7.trans h9.symm) (fun i hi j hj e => ?_),
          by rw [Alt.join_zero, h6], by rw [Alt.join_end (h7.trans h9.symm), h10]⟩
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
        · exact hp.ne_of_lt hi le_rfl (by rw [e, h9, h7])
        · exact h5 u (by rw [← h10, ← e]; exact hp.mem i hi.le)
      rcases h3 with h3 | h3
      · exact .inr ⟨l + 1, hl.add_one, by omega, u, hroot, key v h3 hvC h2⟩
      · have h5 : ∀ x', m v ∉ cluster G m S B φ k x' := by
          intro x' h5
          by_cases h6 : m v = x'
          · exact Set.disjoint_left.1 hSB (h6 ▸ mem_root_of_mem h5) (h6 ▸ (hB v h1).1)
          · exact h2 x' (hm.invol v ▸ (cluster_partner hm hB hSB h5 h6).2)
        have hmvu : m v ≠ u := fun h => h5 u (by rw [h]; exact self_mem_cluster hx)
        refine .inl ⟨l + 1 + 1, hl.add_one.add_one, by omega, u, hroot, ?_⟩
        have h6 := (key (m v) h3 hmv h5).to_partner hm hroot hl.add_one (hfree hmv hmvu)
        rwa [hm.invol] at h6

include hm hB hSB in
/-- Formula (11), first part: at time `k` the search in `cluster l x` has reached exactly the points of `cluster k x`. -/
theorem cluster_eq (hφ : Injective φ) (hfin : ∀ x, (G.neighborSet x).Finite) (hx : x ∈ S) (hkl : k ≤ l) :
    cluster G m S B φ k x = Ev G m (cluster G m S B φ l x) k ∪ Od G m (cluster G m S B φ l x) k := by
  have hroot : ∀ {k}, Free m (cluster G m S B φ k x) = {x} := free_cluster hm hB hSB hx
  refine Subset.antisymm (fun v hv => ?_) ?_
  · rcases cluster_subset hm hB hSB hx hv with ⟨a, h1, h2, u, hu, h⟩ | ⟨a, h1, h2, u, hu, h⟩ <;> rw [hroot] at hu
    · exact .inl ⟨a, h1, h2, u, by rw [hroot]; exact hu, h.mono (cluster_mono hkl)⟩
    · exact .inr ⟨a, h1, h2, u, by rw [hroot]; exact hu, h.mono (cluster_mono hkl)⟩
  · rintro v (⟨a, h1, h2, u, hu, p, hp, h3, rfl⟩ | ⟨a, h1, h2, u, hu, p, hp, h3, rfl⟩) <;> rw [hroot, mem_singleton_iff] at hu
    · exact path_mem_cluster hm hB hSB hφ hfin hx hkl h2 hp (h3.trans hu) a le_rfl
    · exact path_mem_cluster hm hB hSB hφ hfin hx hkl (by omega) hp (h3.trans hu) a le_rfl

include hm hB hSB in
/-- Formula (11), second part: the even places of `cluster k x` are the points that the search in `cluster l x` has reached by even
paths at time `k`. -/
theorem ev_cluster (hφ : Injective φ) (hfin : ∀ x, (G.neighborSet x).Finite) (hx : x ∈ S) (hkl : k ≤ l) :
    Ev G m (cluster G m S B φ k x) k = Ev G m (cluster G m S B φ l x) k := by
  have hroot : ∀ {k}, Free m (cluster G m S B φ k x) = {x} := free_cluster hm hB hSB hx
  refine Subset.antisymm ?_ ?_
  · rintro v ⟨a, h1, h2, u, hu, h⟩
    rw [hroot] at hu
    exact ⟨a, h1, h2, u, by rw [hroot]; exact hu, h.mono (cluster_mono hkl)⟩
  · rintro v ⟨a, h1, h2, u, hu, p, hp, h3, rfl⟩
    rw [hroot, mem_singleton_iff] at hu
    exact ⟨a, h1, h2, u, by rw [hroot, hu]; rfl, p,
      hp.mono fun i hi _ => path_mem_cluster hm hB hSB hφ hfin hx hkl h2 hp (h3.trans hu) i hi, h3, rfl⟩

include hm hB hSB in
/-- Formula (12): if every odd alternating path between different points of `S` has length at least `4l + 3`, then no edge joins the
even places of two different clusters. -/
theorem no_edge_between (hSS : ∀ x ∈ S, m x ∈ S → m x = x) (h10 : ∀ x ∈ S, ∀ x' ∈ S, x ≠ x' → ∀ a, Odd a →
    Reach G m univ a x x' → 4 * l + 3 ≤ a) (hφ : Injective φ) (hkl : k ≤ l) (hx : x ∈ S) (hx' : x' ∈ S) (hne : x ≠ x')
    (hv : v ∈ Ev G m (cluster G m S B φ k x) k) (hw : w ∈ Ev G m (cluster G m S B φ k x') k) : ¬G.Adj v w := by
  intro hvw
  have hvC := ev_subset hv
  have hwC := ev_subset hw
  -- the edge is outside the matching
  have hout : m v ≠ w := by
    intro h
    by_cases h1 : v = x
    · by_cases h2 : w = x'
      · subst h1 h2; exact hvw.ne (hSS v hx (h ▸ hx') ▸ h)
      · have h3 := (cluster_partner hm hB hSB hwC h2).1
        have h4 := (hB w h3).1
        rw [← h, hm.invol, h1] at h4
        exact Set.disjoint_left.1 hSB hx h4
    · exact hne (cluster_unique hφ (h ▸ (cluster_partner hm hB hSB hvC h1).2) hwC)
  obtain ⟨a, ha, hak, u, hu, p, hp, h1, h2⟩ := hv
  obtain ⟨b, hb, hbk, u', hu', q, hq, h3, h4⟩ := hw
  rw [free_cluster hm hB hSB hx, mem_singleton_iff] at hu
  rw [free_cluster hm hB hSB hx', mem_singleton_iff] at hu'
  subst hu hu'
  rw [Nat.even_iff] at ha hb
  have hdis : ∀ {z}, z ∈ cluster G m S B φ k u → z ∉ cluster G m S B φ k u' := fun h h' => hne (cluster_unique hφ h h')
  -- cross the edge and go to the other root
  have h5 : Alt G m univ (0 + a) (step v w) 1 :=
    Alt.step (mem_univ _) (mem_univ _) hvw (by rw [Nat.odd_iff]; exact ⟨fun h => absurd h hout, fun h => by omega⟩)
  have h6 : Alt G m univ (0 + a + 1) (fun i => q (b - i)) b :=
    ((hq.mono fun _ _ _ => mem_univ _).reverse hm).phase (by omega)
  have h7 := h5.append h6 (by simp [step, h4]) (fun i hi j hj e => by
    obtain rfl : i = 0 := by omega
    exact hdis hvC (by rw [show v = q (b - j) by simpa [step] using e]; exact hq.mem _ (by omega)))
  have h8 : Alt.join (step v w) 1 (fun i => q (b - i)) 0 = v := by rw [Alt.join_zero]; simp [step]
  have h9 := (hp.mono (L := univ) fun _ _ _ => mem_univ _).append h7 (by rw [h8, h2]) (fun i hi j hj e => by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [h8] at e
      exact hp.ne_of_lt hi le_rfl (by rw [e, h2])
    · rw [Alt.join_right (by simp [step, h4]) (by omega)] at e
      exact hdis (hp.mem i hi.le) (e ▸ hq.mem _ (by omega)))
  have h11 := h10 _ hx _ hx' hne _ (by rw [Nat.odd_iff]; omega) ⟨_, h9, by rw [Alt.join_zero, h1], by
    rw [Alt.join_end (by rw [h8, h2]), Alt.join_end (q := fun i => q (b - i)) (by simp [step, h4]), Nat.sub_self, h3]⟩
  omega

end Paper10
