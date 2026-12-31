import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Set.Card
import Mathlib.Tactic.IntervalCases

/-!
# Paper 10: alternating paths (Sections 2 and 4)

A matching of a graph is given by its partner map `m`, an involution that moves only the ends of its edges. The points that the
matching does not cover are the fixed points of `m`.

`Alt G m K s p l` says that `p 0, …, p l` is a path of different vertices of the set `K` in which the edge from `p i` to `p (i + 1)`
belongs to the matching if and only if `s + i` is odd. For `s = 0` these are the alternating paths of the paper. The other phases
appear when paths are cut and joined.
-/

namespace Paper10

variable {V : Type*}

/-- `m` is the partner map of a matching of `G`. -/
structure IsMatching (G : SimpleGraph V) (m : V → V) : Prop where
  invol : ∀ v, m (m v) = v
  adj : ∀ v, m v ≠ v → G.Adj v (m v)

/-- Alternating paths inside `K` of length `l`, with a phase `s`. -/
structure Alt (G : SimpleGraph V) (m : V → V) (K : Set V) (s : ℕ) (p : ℕ → V) (l : ℕ) : Prop where
  mem : ∀ i ≤ l, p i ∈ K
  inj : ∀ i ≤ l, ∀ j ≤ l, p i = p j → i = j
  adj : ∀ i < l, G.Adj (p i) (p (i + 1))
  alt : ∀ i < l, (m (p i) = p (i + 1) ↔ Odd (s + i))

/-- An augmenting path of length `l`: an odd alternating path between two unmatched vertices. -/
structure IsAugmenting (G : SimpleGraph V) (m : V → V) (p : ℕ → V) (l : ℕ) : Prop where
  path : Alt G m Set.univ 0 p l
  odd : Odd l
  left : m (p 0) = p 0
  right : m (p l) = p l

/-- The path with the two vertices `u` and `v`. -/
def step (u v : V) (i : ℕ) : V := if i = 0 then u else v

/-- There is an alternating path of length `l` from `y` to `v` inside `K`. -/
def Reach (G : SimpleGraph V) (m : V → V) (K : Set V) (l : ℕ) (y v : V) : Prop :=
  ∃ p, Alt G m K 0 p l ∧ p 0 = y ∧ p l = v

variable {G : SimpleGraph V} {m : V → V} {K L : Set V} {s t l c : ℕ} {p q r : ℕ → V}

theorem IsMatching.injective (hm : IsMatching G m) : Function.Injective m :=
  fun a b h => by rw [← hm.invol a, h, hm.invol]

theorem IsMatching.eq_iff (hm : IsMatching G m) {u v : V} : m u = v ↔ m v = u :=
  ⟨fun h => by rw [← h, hm.invol], fun h => by rw [← h, hm.invol]⟩

namespace Alt

theorem phase (h : Alt G m K s p l) (hst : s % 2 = t % 2) : Alt G m K t p l :=
  ⟨h.mem, h.inj, h.adj, fun i hi => (h.alt i hi).trans (by simp only [Nat.odd_iff]; omega)⟩

theorem mono (h : Alt G m K s p l) (hKL : ∀ i ≤ l, p i ∈ K → p i ∈ L) : Alt G m L s p l :=
  ⟨fun i hi => hKL i hi (h.mem i hi), h.inj, h.adj, h.alt⟩

theorem congr (h : Alt G m K s p l) (hpq : ∀ i ≤ l, p i = q i) : Alt G m K s q l where
  mem i hi := hpq i hi ▸ h.mem i hi
  inj i hi j hj e := h.inj i hi j hj (by rw [hpq i hi, hpq j hj, e])
  adj i hi := by rw [← hpq i hi.le, ← hpq (i + 1) hi]; exact h.adj i hi
  alt i hi := by rw [← hpq i hi.le, ← hpq (i + 1) hi]; exact h.alt i hi

theorem take (h : Alt G m K s p l) (hc : c ≤ l) : Alt G m K s p c :=
  ⟨fun i hi => h.mem i (hi.trans hc), fun i hi j hj => h.inj i (hi.trans hc) j (hj.trans hc),
    fun i hi => h.adj i (hi.trans_le hc), fun i hi => h.alt i (hi.trans_le hc)⟩

theorem drop (h : Alt G m K s p l) (hc : c ≤ l) : Alt G m K (s + c) (fun i => p (c + i)) (l - c) where
  mem i hi := h.mem _ (by omega)
  inj i hi j hj e := by have := h.inj _ (by omega) _ (by omega) e; omega
  adj i hi := h.adj (c + i) (by omega)
  alt i hi := by rw [add_assoc]; exact h.alt (c + i) (by omega)

theorem reverse (hm : IsMatching G m) (h : Alt G m K s p l) : Alt G m K (s + l + 1) (fun i => p (l - i)) l where
  mem i hi := h.mem _ (by omega)
  inj i hi j hj e := by have := h.inj _ (by omega) _ (by omega) e; omega
  adj i hi := by
    have := (h.adj (l - (i + 1)) (by omega)).symm
    rwa [show l - (i + 1) + 1 = l - i by omega] at this
  alt i hi := by
    have := h.alt (l - (i + 1)) (by omega)
    rw [show l - (i + 1) + 1 = l - i by omega] at this
    rw [hm.eq_iff, this]
    simp only [Nat.odd_iff]
    omega

/-- Follow `p` for `a` steps and then `q`. -/
def join (p : ℕ → V) (a : ℕ) (q : ℕ → V) (i : ℕ) : V := if i ≤ a then p i else q (i - a)

theorem join_left {a i : ℕ} (hi : i ≤ a) : join p a q i = p i := ite_eq_left hi

theorem join_right {a i : ℕ} (h : p a = q 0) (hi : a ≤ i) : join p a q i = q (i - a) := by
  rcases hi.eq_or_lt with rfl | hi
  · rw [join_left le_rfl, h, Nat.sub_self]
  · exact ite_eq_right (by omega)

theorem append {a : ℕ} (hp : Alt G m K s p a) (hq : Alt G m K (s + a) q c) (h : p a = q 0)
    (hd : ∀ i < a, ∀ j ≤ c, p i ≠ q j) : Alt G m K s (join p a q) (a + c) where
  mem i hi := by
    rcases le_total i a with h1 | h1
    · rw [join_left h1]; exact hp.mem i h1
    · rw [join_right h h1]; exact hq.mem _ (by omega)
  inj i hi j hj e := by
    rcases le_or_gt i a with h1 | h1 <;> rcases le_or_gt j a with h2 | h2
    · rw [join_left h1, join_left h2] at e; exact hp.inj i h1 j h2 e
    · rw [join_left h1, join_right h h2.le] at e
      rcases h1.eq_or_lt with rfl | h1
      · rw [h] at e; have := hq.inj _ (by omega) _ (by omega) e; omega
      · exact absurd e (hd i h1 _ (by omega))
    · rw [join_left h2, join_right h h1.le] at e
      rcases h2.eq_or_lt with rfl | h2
      · rw [h] at e; have := hq.inj _ (by omega) _ (by omega) e; omega
      · exact absurd e.symm (hd j h2 _ (by omega))
    · rw [join_right h h1.le, join_right h h2.le] at e
      have := hq.inj _ (by omega) _ (by omega) e; omega
  adj i hi := by
    rcases lt_or_ge i a with h1 | h1
    · rw [join_left h1.le, join_left h1]; exact hp.adj i h1
    · rw [join_right h h1, join_right h (by omega), show i + 1 - a = i - a + 1 by omega]
      exact hq.adj _ (by omega)
  alt i hi := by
    rcases lt_or_ge i a with h1 | h1
    · rw [join_left h1.le, join_left h1]; exact hp.alt i h1
    · rw [join_right h h1, join_right h (by omega), show i + 1 - a = i - a + 1 by omega, hq.alt _ (by omega),
        show s + a + (i - a) = s + i by omega]

theorem join_zero {a : ℕ} : join p a q 0 = p 0 := join_left (Nat.zero_le a)

theorem join_end {a : ℕ} (h : p a = q 0) : join p a q (a + c) = q c := by
  rw [join_right h (by omega), Nat.add_sub_cancel_left]

/-- The points of the joined path lie on one of the two paths. -/
theorem join_mem {a : ℕ} (h : p a = q 0) {i : ℕ} (hi : i ≤ a + c) :
    (∃ j ≤ a, join p a q i = p j) ∨ ∃ j ≤ c, join p a q i = q j := by
  rcases le_total i a with h1 | h1
  · exact .inl ⟨i, h1, join_left h1⟩
  · exact .inr ⟨i - a, by omega, join_right h h1⟩

/-- The partner of an inner point of an alternating path lies on the path. -/
theorem partner (hm : IsMatching G m) (h : Alt G m K 0 q l) {j : ℕ} (h0 : 0 < j) (hj : j < l) :
    (Odd j → m (q j) = q (j + 1)) ∧ (Even j → m (q j) = q (j - 1)) := by
  refine ⟨fun h1 => (h.alt j hj).2 (by simpa using h1), fun h1 => ?_⟩
  have h2 := h.alt (j - 1) (by omega)
  rw [Nat.sub_add_cancel h0] at h2
  exact (hm.eq_iff).1 (h2.2 (by rw [Nat.odd_iff]; rw [Nat.even_iff] at h1; omega))

/-- The last step of an even path of positive length follows an edge of the matching. -/
theorem last_even (hm : IsMatching G m) (h : Alt G m K 0 q l) (h0 : 0 < l) (hl : Even l) : m (q l) = q (l - 1) := by
  have h2 := h.alt (l - 1) (by omega)
  rw [Nat.sub_add_cancel h0] at h2
  exact (hm.eq_iff).1 (h2.2 (by rw [Nat.odd_iff]; rw [Nat.even_iff] at hl; omega))

theorem ne_of_lt (h : Alt G m K s q l) {i j : ℕ} (hij : i < j) (hj : j ≤ l) : q i ≠ q j :=
  fun e => hij.ne (h.inj i (hij.le.trans hj) j hj e)

end Alt

theorem Alt.step {u v : V} (hu : u ∈ K) (hv : v ∈ K) (h : G.Adj u v) (hs : m u = v ↔ Odd s) : Alt G m K s (step u v) 1 := by
  refine ⟨fun i _ => ?_, fun i hi j hj e => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · unfold Paper10.step; split_ifs <;> assumption
  · unfold Paper10.step at e
    split_ifs at e with h1 h2 h2
    · omega
    · exact absurd e h.ne
    · exact absurd e.symm h.ne
    · omega
  · obtain rfl : i = 0 := by omega
    simpa [Paper10.step] using h
  · obtain rfl : i = 0 := by omega
    simpa [Paper10.step] using hs

/-- The points of `K` that have no partner inside `K`. -/
def Free (m : V → V) (K : Set V) : Set V := {v | v ∈ K ∧ (m v ∈ K → m v = v)}

theorem free_univ : Free m Set.univ = {v | m v = v} := by
  ext v; simp [Free]

/-- **Lemma 4 (two paths).** Let `p` be an even alternating path from an unmatched vertex to `y`, and let `q` be an odd alternating
path from `y` to `z`. Then there is an odd alternating path from the unmatched vertex to `y` or to `z` of length at most the sum of
the two lengths. It uses only vertices of the two paths. -/
theorem lemma4_paths (hm : IsMatching G m) {a b : ℕ} (hp : Alt G m K 0 p a) (hq : Alt G m K 0 q b) (ha : Even a) (hb : Odd b)
    (h0 : p 0 ∈ Free m K) (hy : p a = q 0) :
    ∃ r l, Alt G m K 0 r l ∧ Odd l ∧ l ≤ a + b ∧ r 0 = p 0 ∧ (r l = q 0 ∨ r l = q b) ∧
      ∀ i ≤ l, (∃ j ≤ a, r i = p j) ∨ ∃ j ≤ b, r i = q j := by
  classical
  have hex : ∃ i, i ≤ a ∧ ∃ j ≤ b, p i = q j := ⟨a, le_rfl, 0, Nat.zero_le _, hy⟩
  -- the first vertex of `p` on `q`
  obtain ⟨hIa, j, hj, hij⟩ := Nat.find_spec hex
  set I := Nat.find hex with hI
  have hfirst : ∀ i < I, ∀ j ≤ b, p i ≠ q j := fun i hi j hj e =>
    Nat.find_min hex hi ⟨by omega, j, hj, e⟩
  have hpI := hp.take hIa
  have fwd : ∀ {c : ℕ}, (0 + j) % 2 = (0 + I) % 2 → c = b - j → Odd (I + c) → I + c ≤ a + b →
      ∃ r l, Alt G m K 0 r l ∧ Odd l ∧ l ≤ a + b ∧ r 0 = p 0 ∧ (r l = q 0 ∨ r l = q b) ∧
        ∀ i ≤ l, (∃ j ≤ a, r i = p j) ∨ ∃ j ≤ b, r i = q j := by
    rintro c h1 rfl h2 h3
    have h4 : p I = q (j + 0) := hij
    refine ⟨Alt.join p I fun i => q (j + i), I + (b - j), hpI.append ((hq.drop hj).phase h1) h4
      (fun i hi k hk => hfirst i hi _ (by omega)), h2, h3, Alt.join_zero, .inr ?_, fun i hi => ?_⟩
    · rw [Alt.join_end (q := fun i => q (j + i)) h4, Nat.add_sub_cancel' hj]
    · rcases Alt.join_mem (q := fun i => q (j + i)) h4 hi with ⟨k, hk, e⟩ | ⟨k, hk, e⟩
      · exact .inl ⟨k, hk.trans hIa, e⟩
      · exact .inr ⟨j + k, by omega, e⟩
  have bwd : (0 + j + 1) % 2 = (0 + I) % 2 → Odd (I + j) → I + j ≤ a + b →
      ∃ r l, Alt G m K 0 r l ∧ Odd l ∧ l ≤ a + b ∧ r 0 = p 0 ∧ (r l = q 0 ∨ r l = q b) ∧
        ∀ i ≤ l, (∃ j ≤ a, r i = p j) ∨ ∃ j ≤ b, r i = q j := by
    intro h1 h2 h3
    have h4 : p I = q (j - 0) := hij
    refine ⟨Alt.join p I fun i => q (j - i), I + j, hpI.append (((hq.take hj).reverse hm).phase h1) h4
      (fun i hi k hk => hfirst i hi _ (by omega)), h2, h3, Alt.join_zero, .inl ?_, fun i hi => ?_⟩
    · rw [Alt.join_end (q := fun i => q (j - i)) h4, Nat.sub_self]
    · rcases Alt.join_mem (q := fun i => q (j - i)) h4 hi with ⟨k, hk, e⟩ | ⟨k, hk, e⟩
      · exact .inl ⟨k, hk.trans hIa, e⟩
      · exact .inr ⟨j - k, by omega, e⟩
  rw [Nat.even_iff] at ha
  have hb' := hb
  rw [Nat.odd_iff] at hb'
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · -- the two paths have only `y` in common
    have h1 : I = a := hp.inj I hIa a le_rfl (by rw [hij, hy])
    exact fwd (by omega) rfl (by rw [Nat.odd_iff]; omega) (by omega)
  rcases hj.eq_or_lt with rfl | hjb
  · -- the first common vertex is `z`
    rcases Nat.even_or_odd I with h1 | h1
    · rw [Nat.even_iff] at h1
      exact bwd (by omega) (by rw [Nat.odd_iff]; omega) (by omega)
    · rw [Nat.odd_iff] at h1
      exact fwd (by omega) rfl (by rw [Nat.odd_iff]; omega) (by omega)
  · -- the first common vertex is an inner vertex of `q`
    obtain ⟨k, hk, hkj⟩ : ∃ k ≤ b, m (p I) = q k := by
      rcases Nat.even_or_odd j with h1 | h1
      · exact ⟨j - 1, by omega, by rw [hij]; exact (hq.partner hm hj0 hjb).2 h1⟩
      · exact ⟨j + 1, hjb, by rw [hij]; exact (hq.partner hm hj0 hjb).1 h1⟩
    have hne : m (p I) ≠ p I := by
      rw [hij]
      rcases Nat.even_or_odd j with h1 | h1
      · rw [(hq.partner hm hj0 hjb).2 h1]; exact hq.ne_of_lt (by omega) hj
      · rw [(hq.partner hm hj0 hjb).1 h1]; exact (hq.ne_of_lt (Nat.lt_succ_self j) hjb).symm
    have hI0 : 0 < I := by
      refine Nat.pos_of_ne_zero fun h1 => hne ?_
      rw [h1] at hkj ⊢
      exact h0.2 (hkj ▸ hq.mem k hk)
    have hodd : Odd I := by
      have h2 := hp.alt (I - 1) (by omega)
      rw [Nat.sub_add_cancel hI0] at h2
      have h3 : ¬Odd (0 + (I - 1)) := fun h4 => hfirst (I - 1) (by omega) k hk (by rw [← hkj, ← (hm.eq_iff).1 (h2.2 h4)])
      rw [Nat.odd_iff] at h3 ⊢
      omega
    rw [Nat.odd_iff] at hodd
    rcases Nat.even_or_odd j with h1 | h1
    · rw [Nat.even_iff] at h1
      exact bwd (by omega) (by rw [Nat.odd_iff]; omega) (by omega)
    · rw [Nat.odd_iff] at h1
      exact fwd (by omega) rfl (by rw [Nat.odd_iff]; omega) (by omega)

/-- **Lemma 4 (two paths)** in terms of the relation `Reach`. -/
theorem lemma4 (hm : IsMatching G m) {a b : ℕ} {z₀ y z : V} (hz₀ : z₀ ∈ Free m K) (ha : Even a) (hb : Odd b)
    (hp : Reach G m K a z₀ y) (hq : Reach G m K b y z) :
    ∃ l, Odd l ∧ l ≤ a + b ∧ (Reach G m K l z₀ y ∨ Reach G m K l z₀ z) := by
  obtain ⟨p, hp, rfl, hpy⟩ := hp
  obtain ⟨q, hq, hqy, rfl⟩ := hq
  obtain ⟨r, l, hr, hl, hle, h0, h1, -⟩ := lemma4_paths hm hp hq ha hb hz₀ (hpy.trans hqy.symm)
  refine ⟨l, hl, hle, ?_⟩
  rcases h1 with h1 | h1
  · exact .inl ⟨r, hr, h0, h1.trans hqy⟩
  · exact .inr ⟨r, hr, h0, h1⟩

end Paper10
