import Paper10.Paths
import Mathlib.Data.ENat.Lattice

/-!
# Paper 10: tails, heads and double vertices (Section 4)

Let `K` be a set of vertices. The search starts at all points of `Free m K`, the points without a partner inside `K`, and follows
alternating paths inside `K`. For a finite graph with one root `x` we have `Free m K = {x}`. In Section 5 the same definitions are
used with `K = Set.univ`, and the search starts at all unmatched points.

`Ev k` and `Od k` are the sets `E_k` and `O_k` of the paper, and `Tail k`, `Head k` and `Dbl k` are `T_k`, `H_k` and `B_k`.
-/

namespace Paper10

variable {V : Type*} (G : SimpleGraph V) (m : V → V) (K : Set V)

/-- The smallest length `e(v)` of an even alternating path from a root to `v`, or `∞`. -/
noncomputable def eLen (v : V) : ℕ∞ := ⨅ l ∈ {l : ℕ | Even l ∧ ∃ x ∈ Free m K, Reach G m K l x v}, (l : ℕ∞)

/-- The smallest length `o(v)` of an odd alternating path from a root to `v`, or `∞`. -/
noncomputable def oLen (v : V) : ℕ∞ := ⨅ l ∈ {l : ℕ | Odd l ∧ ∃ x ∈ Free m K, Reach G m K l x v}, (l : ℕ∞)

/-- The set `E_k` of the points that an even path of length at most `2k` reaches. -/
def Ev (k : ℕ) : Set V := {v | ∃ l, Even l ∧ l ≤ 2 * k ∧ ∃ x ∈ Free m K, Reach G m K l x v}

/-- The set `O_k` of the points that an odd path of length at most `2k - 1` reaches. -/
def Od (k : ℕ) : Set V := {v | ∃ l, Odd l ∧ l + 1 ≤ 2 * k ∧ ∃ x ∈ Free m K, Reach G m K l x v}

/-- The tails. -/
def Tail (k : ℕ) : Set V := Ev G m K k \ Od G m K k

/-- The heads. -/
def Head (k : ℕ) : Set V := Od G m K k \ Ev G m K k

/-- The double vertices. -/
def Dbl (k : ℕ) : Set V := Ev G m K k ∩ Od G m K k

variable {G m K} {k k' l : ℕ} {u v x y z : V}

theorem natCast_iInf_le_iff {S : Set ℕ} {n : ℕ} : ⨅ l ∈ S, (l : ℕ∞) ≤ n ↔ ∃ l ∈ S, l ≤ n := by
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ ⨅ l ∈ S, (l : ℕ∞) := le_iInf₂ fun l hl => by exact_mod_cast hcon l hl
    exact absurd (h1.trans h) (by exact_mod_cast Nat.not_succ_le_self n)
  · rintro ⟨l, hl, hln⟩
    exact (iInf₂_le l hl).trans (by exact_mod_cast hln)

/-- `E_k` consists of the points with `e(v) ≤ 2k`. -/
theorem mem_ev_iff : v ∈ Ev G m K k ↔ eLen G m K v ≤ (2 * k : ℕ) := by
  rw [eLen, natCast_iInf_le_iff]
  exact ⟨fun ⟨l, h1, h2, h3⟩ => ⟨l, ⟨h1, h3⟩, h2⟩, fun ⟨l, ⟨h1, h3⟩, h2⟩ => ⟨l, h1, h2, h3⟩⟩

/-- `O_k` consists of the points with `o(v) ≤ 2k - 1`. -/
theorem mem_od_iff : v ∈ Od G m K k ↔ oLen G m K v + 1 ≤ (2 * k : ℕ) := by
  have h0 : ∀ a : ℕ∞, a + 1 ≤ (2 * k : ℕ) ↔ 1 ≤ k ∧ a ≤ (2 * k - 1 : ℕ) := by
    intro a
    induction a using ENat.recTopCoe with
    | top =>
      rw [top_add]
      exact ⟨fun h => absurd h (not_le.2 (ENat.natCast_lt_top _)), fun h => absurd h.2 (not_le.2 (ENat.natCast_lt_top _))⟩
    | coe a =>
      rw [show (a : ℕ∞) + 1 = ((a + 1 : ℕ) : ℕ∞) by push_cast; rfl, Nat.cast_le, Nat.cast_le]
      omega
  rw [h0, oLen, natCast_iInf_le_iff]
  constructor
  · rintro ⟨l, h1, h2, h3⟩
    exact ⟨by omega, l, ⟨h1, h3⟩, by omega⟩
  · rintro ⟨h0, l, ⟨h1, h3⟩, h2⟩
    exact ⟨l, h1, by omega, h3⟩

theorem Reach.mono {L : Set V} (h : Reach G m K l y v) (hKL : K ⊆ L) : Reach G m L l y v := by
  obtain ⟨p, hp, h1, h2⟩ := h
  exact ⟨p, hp.mono fun i _ hi => hKL hi, h1, h2⟩

theorem Reach.mem_left (h : Reach G m K l y v) : y ∈ K := by
  obtain ⟨p, hp, rfl, -⟩ := h; exact hp.mem 0 (Nat.zero_le _)

theorem Reach.mem_right (h : Reach G m K l y v) : v ∈ K := by
  obtain ⟨p, hp, -, rfl⟩ := h; exact hp.mem l le_rfl

theorem reach_zero : Reach G m K 0 y v ↔ y ∈ K ∧ y = v := by
  constructor
  · intro h
    obtain ⟨p, hp, h1, h2⟩ := h
    exact ⟨h1 ▸ hp.mem 0 le_rfl, by rw [← h1, ← h2]⟩
  · rintro ⟨h, rfl⟩
    exact ⟨fun _ => y, ⟨fun _ _ => h, fun i hi j hj _ => by omega, fun i hi => absurd hi (Nat.not_lt_zero i),
      fun i hi => absurd hi (Nat.not_lt_zero i)⟩, rfl, rfl⟩

theorem Reach.eq_of_odd_self (h : Reach G m K l y y) : l = 0 := by
  obtain ⟨p, hp, h1, h2⟩ := h
  exact hp.inj l le_rfl 0 (Nat.zero_le _) (by rw [h1, h2])

/-- One step along an edge outside the matching. -/
theorem reach_one (hy : y ∈ K) (hz : z ∈ K) (h : G.Adj y z) (hm : m y ≠ z) : Reach G m K 1 y z := by
  refine ⟨fun i => if i = 0 then y else z, ⟨fun i _ => ?_, fun i hi j hj e => ?_, fun i hi => ?_, fun i hi => ?_⟩, by simp, by simp⟩
  · split_ifs <;> assumption
  · split_ifs at e with h1 h2 h2
    · omega
    · exact absurd e h.ne
    · exact absurd e.symm h.ne
    · omega
  · obtain rfl : i = 0 := by omega
    simpa using h
  · obtain rfl : i = 0 := by omega
    simpa using hm

theorem ev_subset : Ev G m K k ⊆ K := fun _ ⟨_, _, _, _, _, h⟩ => h.mem_right

theorem od_subset : Od G m K k ⊆ K := fun _ ⟨_, _, _, _, _, h⟩ => h.mem_right

theorem ev_mono (h : k ≤ k') : Ev G m K k ⊆ Ev G m K k' := fun _ ⟨l, h1, h2, h3⟩ => ⟨l, h1, by omega, h3⟩

theorem od_mono (h : k ≤ k') : Od G m K k ⊆ Od G m K k' := fun _ ⟨l, h1, h2, h3⟩ => ⟨l, h1, by omega, h3⟩

theorem dbl_mono (h : k ≤ k') : Dbl G m K k ⊆ Dbl G m K k' := Set.inter_subset_inter (ev_mono h) (od_mono h)

theorem ev_zero : Ev G m K 0 = Free m K := by
  ext v
  constructor
  · rintro ⟨l, -, h2, x, hx, h⟩
    obtain rfl : l = 0 := by omega
    rw [reach_zero] at h
    exact h.2 ▸ hx
  · exact fun h => ⟨0, Even.zero, le_rfl, v, h, reach_zero.2 ⟨h.1, rfl⟩⟩

theorem free_subset_ev : Free m K ⊆ Ev G m K k := ev_zero (G := G) ▸ ev_mono (Nat.zero_le k)

theorem od_zero : Od G m K 0 = ∅ := by
  ext v
  simp only [Od, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨l, -, h2, -⟩
  omega

/-- A point outside `Free m K` has its partner in `K`. -/
theorem partner_mem (hv : v ∈ K) (hf : v ∉ Free m K) : m v ∈ K ∧ m v ≠ v := by
  by_contra h
  exact hf ⟨hv, fun h1 => by_contra fun h2 => h ⟨h1, h2⟩⟩

theorem partner_notMem_free (hm : IsMatching G m) (hv : v ∈ K) (hf : v ∉ Free m K) : m v ∉ Free m K := fun h =>
  (partner_mem hv hf).2 (by have := h.2 (by rwa [hm.invol]); rw [hm.invol] at this; exact this.symm)

/-- An odd path to `v` can be continued to the partner of `v`. -/
theorem Reach.to_partner (hm : IsMatching G m) (hx : x ∈ Free m K) (h : Reach G m K l x v) (hl : Odd l) (hf : v ∉ Free m K) :
    Reach G m K (l + 1) x (m v) := by
  obtain ⟨h1, h2⟩ := partner_mem h.mem_right hf
  obtain ⟨p, hp, rfl, rfl⟩ := h
  -- the partner does not lie on the path
  have hoff : ∀ i ≤ l, p i ≠ m (p l) := by
    intro i hi e
    rcases hi.eq_or_lt with rfl | hi
    · exact h2 e.symm
    have h3 : m (p i) = p l := by rw [e, hm.invol]
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · have h4 := hx.2 (by rw [h3]; exact hp.mem l le_rfl)
      exact hp.ne_of_lt hi le_rfl (by rw [← h3, h4])
    rcases Nat.even_or_odd i with h4 | h4
    · rw [(hp.partner hm h0 hi).2 h4] at h3
      exact hp.ne_of_lt (by omega) le_rfl h3
    · rw [(hp.partner hm h0 hi).1 h4] at h3
      have := hp.inj _ (by omega) l le_rfl h3
      rw [Nat.odd_iff] at hl h4
      omega
  have hq : Alt G m K (0 + l) (fun i => if i = 0 then p l else m (p l)) 1 := by
    refine ⟨fun i _ => ?_, fun i hi j hj e => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · split_ifs
      · exact hp.mem l le_rfl
      · exact h1
    · split_ifs at e with h3 h4 h4
      · omega
      · exact absurd e.symm h2
      · exact absurd e h2
      · omega
    · obtain rfl : i = 0 := by omega
      simpa using hm.adj _ h2
    · obtain rfl : i = 0 := by omega
      simpa using hl
  refine ⟨_, hp.append hq (by simp) fun i hi j hj => ?_, Alt.join_zero, ?_⟩
  · split_ifs
    · exact hp.ne_of_lt hi le_rfl
    · exact hoff i hi.le
  · rw [Alt.join_end (by simp)]; simp

/-- The last step of an even path to `v` comes from the partner of `v`. -/
theorem Reach.from_partner (hm : IsMatching G m) (h : Reach G m K l x v) (hl : Even l) (h0 : 0 < l) :
    Reach G m K (l - 1) x (m v) := by
  obtain ⟨p, hp, rfl, rfl⟩ := h
  exact ⟨p, hp.take (Nat.sub_le l 1), rfl, (hp.last_even hm h0 hl).symm⟩

/-- Formula (4): `e(v*) = o(v) + 1` for every vertex `v` that is not a root. -/
theorem partner_mem_ev_iff (hm : IsMatching G m) (hv : v ∈ K) (hf : v ∉ Free m K) : m v ∈ Ev G m K k ↔ v ∈ Od G m K k := by
  constructor
  · rintro ⟨l, h1, h2, x, hx, h⟩
    have h0 : 0 < l := by
      refine Nat.pos_of_ne_zero fun h0 => partner_notMem_free hm hv hf ?_
      rw [h0, reach_zero] at h
      exact h.2 ▸ hx
    refine ⟨l - 1, ?_, by omega, x, hx, ?_⟩
    · rw [Nat.odd_iff]; rw [Nat.even_iff] at h1; omega
    · simpa only [hm.invol] using h.from_partner hm h1 h0
  · rintro ⟨l, h1, h2, x, hx, h⟩
    exact ⟨l + 1, h1.add_one, h2, x, hx, h.to_partner hm hx h1 hf⟩

theorem partner_mem_od_iff (hm : IsMatching G m) (hv : v ∈ K) (hf : v ∉ Free m K) : m v ∈ Od G m K k ↔ v ∈ Ev G m K k := by
  rw [← partner_mem_ev_iff hm (partner_mem hv hf).1 (partner_notMem_free hm hv hf), hm.invol]

/-- Formula (4) with the lengths. -/
theorem eLen_partner (hm : IsMatching G m) (hv : v ∈ K) (hf : v ∉ Free m K) : eLen G m K (m v) = oLen G m K v + 1 := by
  refine eq_of_forall_ge_iff fun c => ?_
  have key : ∀ k : ℕ, eLen G m K (m v) ≤ (2 * k : ℕ) ↔ oLen G m K v + 1 ≤ (2 * k : ℕ) := fun k => by
    rw [← mem_ev_iff, ← mem_od_iff, partner_mem_ev_iff hm hv hf]
  have even_val : ∀ n : ℕ, ∀ S : Set ℕ, (∀ l ∈ S, Even l) → (⨅ l ∈ S, (l : ℕ∞) ≤ n ↔ ⨅ l ∈ S, (l : ℕ∞) ≤ (2 * (n / 2) : ℕ)) := by
    intro n S hS
    rw [natCast_iInf_le_iff, natCast_iInf_le_iff]
    exact ⟨fun ⟨l, h1, h2⟩ => ⟨l, h1, by have := hS l h1; rw [Nat.even_iff] at this; omega⟩, fun ⟨l, h1, h2⟩ => ⟨l, h1, by omega⟩⟩
  induction c using ENat.recTopCoe with
  | top => simp
  | coe n =>
    rw [eLen, even_val n {l : ℕ | Even l ∧ ∃ x ∈ Free m K, Reach G m K l x (m v)} fun l hl => hl.1, ← eLen, key]
    constructor
    · exact fun h => h.trans (by exact_mod_cast Nat.mul_div_le n 2)
    · intro h
      have h1 : oLen G m K v ≤ n := le_self_add.trans h
      rw [oLen, natCast_iInf_le_iff] at h1
      obtain ⟨l₀, hl₀, -⟩ := h1
      -- the least odd length is attained
      have h2 : ∃ l ∈ {l : ℕ | Odd l ∧ ∃ x ∈ Free m K, Reach G m K l x v}, oLen G m K v = l := by
        classical
        have hne : ∃ l, l ∈ {l : ℕ | Odd l ∧ ∃ x ∈ Free m K, Reach G m K l x v} := ⟨l₀, hl₀⟩
        refine ⟨Nat.find hne, Nat.find_spec hne, le_antisymm (iInf₂_le _ (Nat.find_spec hne)) (le_iInf₂ fun l hl => ?_)⟩
        exact_mod_cast Nat.find_min' hne hl
      obtain ⟨l, ⟨hl, -⟩, h3⟩ := h2
      rw [h3] at h ⊢
      have h4 : l + 1 ≤ n := by exact_mod_cast h
      have h5 : l + 1 ≤ 2 * (n / 2) := by rw [Nat.odd_iff] at hl; omega
      exact_mod_cast h5

variable (hd : Disjoint (Free m K) (Od G m K k))
include hd

/-- The partner map sends the heads onto the tails that are not roots. -/
theorem image_head (hm : IsMatching G m) : m '' Head G m K k = Tail G m K k \ Free m K := by
  ext w
  constructor
  · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
    have hv := od_subset h1
    have hf : v ∉ Free m K := fun h => Set.disjoint_left.1 hd h h1
    exact ⟨⟨(partner_mem_ev_iff hm hv hf).2 h1, fun h => h2 ((partner_mem_od_iff hm hv hf).1 h)⟩, partner_notMem_free hm hv hf⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hw := ev_subset h1
    exact ⟨m w, ⟨(partner_mem_od_iff hm hw h3).2 h1, fun h => h2 ((partner_mem_ev_iff hm hw h3).1 h)⟩, hm.invol w⟩

/-- The partner map sends the double vertices to double vertices. -/
theorem partner_mem_dbl (hm : IsMatching G m) (h : v ∈ Dbl G m K k) : m v ∈ Dbl G m K k ∧ m v ≠ v := by
  have hv := ev_subset h.1
  have hf : v ∉ Free m K := fun h1 => Set.disjoint_left.1 hd h1 h.2
  exact ⟨⟨(partner_mem_ev_iff hm hv hf).2 h.2, (partner_mem_od_iff hm hv hf).2 h.1⟩, (partner_mem hv hf).2⟩

omit hd

/-- With one root there is no odd path back to the root. -/
theorem disjoint_free_od {x : V} (hx : Free m K = {x}) : Disjoint (Free m K) (Od G m K k) := by
  rw [Set.disjoint_left]
  rintro v hv ⟨l, h1, -, u, hu, h⟩
  rw [hx, Set.mem_singleton_iff] at hv hu
  subst hv hu
  rw [h.eq_of_odd_self] at h1
  exact absurd h1 (by decide)

/-- Formula (5): there is one more tail than there are heads. -/
theorem card_tail (hm : IsMatching G m) {x : V} (hx : Free m K = {x}) (hK : K.Finite) :
    (Tail G m K k).ncard = (Head G m K k).ncard + 1 := by
  have h1 := image_head (disjoint_free_od (G := G) (k := k) hx) hm
  have hxT : x ∈ Tail G m K k := by
    have h2 : x ∈ Free m K := by rw [hx]; rfl
    exact ⟨free_subset_ev h2, fun h3 => Set.disjoint_left.1 (disjoint_free_od (G := G) (k := k) hx) h2 h3⟩
  have hT : (Tail G m K k).Finite := hK.subset (Set.sdiff_subset.trans ev_subset)
  rw [← Set.ncard_image_of_injective (Head G m K k) hm.injective, h1, hx, Set.ncard_sdiff_singleton_add_one hxT hT]

/-- The partner of a tail is not a tail and not a double vertex. -/
theorem partner_ne_of_tail (hm : IsMatching G m) (hy : y ∈ Tail G m K k) (hz : z ∈ Ev G m K k) (hyz : y ≠ z) : m y ≠ z := by
  rintro rfl
  have hyK := ev_subset hy.1
  have hf : y ∉ Free m K := fun h => hyz (h.2 (ev_subset hz)).symm
  exact hy.2 ((partner_mem_ev_iff hm hyK hf).1 hz)

/-- Formula (6): one of two neighboring tails becomes double in the next step. -/
theorem tail_adj (hm : IsMatching G m) (hy : y ∈ Tail G m K k) (hz : z ∈ Tail G m K k) (h : G.Adj y z) :
    y ∈ Od G m K (k + 1) ∨ z ∈ Od G m K (k + 1) := by
  have h1 := reach_one (ev_subset hy.1) (ev_subset hz.1) h (partner_ne_of_tail hm hy hz.1 h.ne)
  obtain ⟨a, ha, hak, x, hx, hp⟩ := hy.1
  obtain ⟨l, hl, hle, h2 | h2⟩ := lemma4 hm hx ha odd_one hp h1
  · exact .inl ⟨l, hl, by omega, x, hx, h2⟩
  · exact .inr ⟨l, hl, by omega, x, hx, h2⟩

end Paper10
