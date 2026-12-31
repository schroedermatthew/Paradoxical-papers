import Paper1.Boundary

/-!
# Paper 1: the compact family of words (Section 6.5)

`WordFamily` is the family `w(α)` of the text. The binary sequence `α` is written at the positions `pos i`,
with `a` for 0 and `b` for 1, and all other letters are common. Every finite reduced word occurs
arbitrarily far out in the common letters. Positions are counted from 0, so the paper's `N_{i+1}` is
`pos i + 1`.

`exists_wordFamily` constructs the family with positions beyond any given bounds. The rest of the file
proves the statements of the text on cancellation and separation.
-/

namespace Paper1

open Topology

/-- The letter that records a bit: `a` for 0 and `b` for 1. -/
def bit (x : Bool) : Letter := (x, true)

theorem bit_injective : Function.Injective bit := fun _ _ h => congrArg Prod.fst h

theorem bit_ne_bar_bit (x y : Bool) : bit x ≠ bar (bit y) := by
  cases x <;> cases y <;> decide

/-- A finite word is **reduced** if no letter is followed by its inverse. -/
def Reduced (v : List Letter) : Prop := v.IsChain fun l m => m ≠ bar l

/-- This is Mathlib's notion of a reduced word. -/
theorem reduced_iff {v : List Letter} : Reduced v ↔ FreeGroup.IsReduced v := by
  have h : ∀ l m : Letter, m ≠ bar l ↔ (l.1 = m.1 → l.2 = m.2) := by decide
  unfold Reduced FreeGroup.IsReduced
  simp only [h]

/-! ### Finite blocks -/

theorem reduced_replicate (n : ℕ) : Reduced (List.replicate n (bit false)) :=
  List.isChain_replicate_of_rel n (bit_ne_bar_bit false false)

/-- **A common block** (Section 6.5). It begins and ends with `a`, is as long as we want, and contains a
prescribed reduced word. The letters that connect the parts avoid cancellation. -/
theorem exists_block {v : List Letter} (hv : Reduced v) (n : ℕ) : ∃ c : List Letter, Reduced c ∧
    c.head? = some (bit false) ∧ c.getLast? = some (bit false) ∧ n ≤ c.length ∧ v <:+: c := by
  cases v with
  | nil =>
    refine ⟨List.replicate (n + 1) (bit false), reduced_replicate _, ?_, ?_, ?_,
      ⟨[], List.replicate (n + 1) (bit false), rfl⟩⟩
    · rfl
    · rw [List.getLast?_replicate, if_neg (Nat.succ_ne_zero n)]
    · rw [List.length_replicate]
      exact Nat.le_succ n
  | cons l v =>
    obtain ⟨m, h1, h2⟩ := exists_letter l (bit false)
    obtain ⟨x, hx⟩ : ∃ x, (l :: v).getLast? = some x := ⟨_, List.getLast?_eq_some_getLast (by simp)⟩
    obtain ⟨m', h3, h4⟩ := exists_letter (bit false) x
    refine ⟨[bit false, m] ++ (l :: v) ++ (m' :: List.replicate (n + 1) (bit false)), ?_, rfl, ?_, ?_,
      ⟨[bit false, m], m' :: List.replicate (n + 1) (bit false), rfl⟩⟩
    · refine List.isChain_append.2 ⟨List.isChain_append.2 ⟨?_, hv, ?_⟩, ?_, ?_⟩
      · exact List.isChain_cons_cons.2 ⟨h2, List.isChain_singleton m⟩
      · intro y hy z hz
        obtain rfl : m = y := by simpa using hy
        obtain rfl : l = z := by simpa using hz
        exact h1
      · refine List.isChain_cons.2 ⟨fun y hy => ?_, reduced_replicate _⟩
        obtain rfl : bit false = y := by simpa [List.replicate_succ] using hy
        exact h3
      · intro y hy z hz
        obtain rfl : x = y := by
          rw [List.getLast?_append, hx] at hy
          simpa using hy
        obtain rfl : m' = z := by simpa using hz
        exact h4
    · rw [List.getLast?_append, List.getLast?_cons, List.getLast?_replicate,
        if_neg (Nat.succ_ne_zero n)]
      rfl
    · simp only [List.length_append, List.length_cons, List.length_replicate]
      omega

/-! ### Infinite words from blocks -/

section Stages

variable (c : ℕ → List Letter) (α : ℕ → Bool)

/-- The first `i` stages: a common block, then the letter of a bit, and so on. -/
def stage : ℕ → List Letter
  | 0 => []
  | i + 1 => stage i ++ (c i ++ [bit (α i)])

/-- The length of the first `i` stages. -/
def len : ℕ → ℕ
  | 0 => 0
  | i + 1 => len i + (c i).length + 1

theorem length_stage (i : ℕ) : (stage c α i).length = len c i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [stage, len, List.length_append, List.length_append, ih, List.length_singleton, Nat.add_assoc]

theorem le_len (i : ℕ) : i ≤ len c i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [len]
    omega

theorem stage_prefix {i j : ℕ} (h : i ≤ j) : stage c α i <+: stage c α j := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (List.prefix_append _ _)

/-- The letter at position `n` of the infinite word. -/
def letterAt (n : ℕ) : Letter := (stage c α (n + 1)).getD n (bit false)

theorem getElem?_stage {i n : ℕ} (h : n < len c i) :
    (stage c α i)[n]? = some (letterAt c α n) := by
  have key : ∀ {l l' : List Letter}, l <+: l' → n < l.length → l'[n]? = l[n]? := by
    rintro l _ ⟨t, rfl⟩ hn
    exact List.getElem?_append_left hn
  have h1 : n < (stage c α (n + 1)).length := by
    rw [length_stage]
    exact le_len c (n + 1)
  have h2 : (stage c α (n + 1))[n]? = some (letterAt c α n) := by
    rw [letterAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
    rfl
  rw [← h2]
  rcases Nat.le_total i (n + 1) with h3 | h3
  · exact (key (stage_prefix c α h3) (by rwa [length_stage])).symm
  · exact key (stage_prefix c α h3) h1

/-- The letters of a common block. -/
theorem getElem?_block {i k : ℕ} (hk : k < (c i).length) :
    (c i)[k]? = some (letterAt c α (len c i + k)) := by
  rw [← getElem?_stage c α (i := i + 1) (by rw [len]; omega), stage,
    List.getElem?_append_right (by rw [length_stage]; omega), length_stage, Nat.add_sub_cancel_left,
    List.getElem?_append_left hk]

/-- The letter of a bit. -/
theorem letterAt_bit (i : ℕ) : letterAt c α (len c i + (c i).length) = bit (α i) := by
  have h := getElem?_stage c α (i := i + 1) (n := len c i + (c i).length) (by rw [len]; omega)
  rw [stage, List.getElem?_append_right (by rw [length_stage]; omega), length_stage,
    Nat.add_sub_cancel_left, List.getElem?_append_right le_rfl, Nat.sub_self] at h
  exact (Option.some.inj h).symm

/-- Every position lies in a common block or carries a bit. -/
theorem exists_stage (n : ℕ) : ∃ i, len c i ≤ n ∧ n < len c (i + 1) := by
  have key : ∀ j, n < len c j → ∃ i, len c i ≤ n ∧ n < len c (i + 1) := by
    intro j
    induction j with
    | zero => exact fun h => absurd h (Nat.not_lt_zero n)
    | succ j ih =>
      intro h
      rcases Nat.lt_or_ge n (len c j) with h1 | h1
      · exact ih h1
      · exact ⟨j, h1, h⟩
  exact key (n + 1) (le_len c (n + 1))

variable {c}

theorem reduced_stage (hc : ∀ i, Reduced (c i)) (hh : ∀ i, (c i).head? = some (bit false))
    (hl : ∀ i, (c i).getLast? = some (bit false)) (i : ℕ) : Reduced (stage c α i) := by
  have h1 : ∀ i, Reduced (c i ++ [bit (α i)]) := by
    refine fun i => List.isChain_append.2 ⟨hc i, List.isChain_singleton _, fun y hy z hz => ?_⟩
    rw [hl i] at hy
    obtain rfl : bit false = y := by simpa using hy
    obtain rfl : bit (α i) = z := by simpa using hz
    exact bit_ne_bar_bit _ _
  have h2 : ∀ i, ∀ y ∈ (stage c α i).getLast?, ∃ x, y = bit x := by
    intro i y hy
    cases i with
    | zero => exact absurd hy (by simp [stage])
    | succ i =>
      rw [stage, ← List.append_assoc, List.getLast?_append] at hy
      exact ⟨α i, by simpa using hy.symm⟩
  induction i with
  | zero => exact List.isChain_nil
  | succ i ih =>
    refine List.isChain_append.2 ⟨ih, h1 i, fun y hy z hz => ?_⟩
    obtain ⟨x, rfl⟩ := h2 i y hy
    rw [List.head?_append, hh i] at hz
    obtain rfl : bit false = z := by simpa using hz
    exact bit_ne_bar_bit _ _

theorem letterAt_reduced (hc : ∀ i, Reduced (c i)) (hh : ∀ i, (c i).head? = some (bit false))
    (hl : ∀ i, (c i).getLast? = some (bit false)) (n : ℕ) :
    letterAt c α (n + 1) ≠ bar (letterAt c α n) := by
  have h1 : n + 1 < (stage c α (n + 2)).length := by
    rw [length_stage]
    exact le_len c (n + 2)
  have h2 := List.isChain_iff_getElem.1 (reduced_stage α hc hh hl (n + 2)) n h1
  have h3 := getElem?_stage c α (i := n + 2) (n := n + 1) (by rwa [length_stage] at h1)
  have h4 := getElem?_stage c α (i := n + 2) (n := n) (by rw [length_stage] at h1; omega)
  rw [List.getElem?_eq_getElem h1] at h3
  rw [List.getElem?_eq_getElem (Nat.lt_of_succ_lt h1)] at h4
  rwa [Option.some.inj h3, Option.some.inj h4] at h2

end Stages

/-! ### The family -/

/-- **The family of words of Section 6.5.** The word of `α` has the letter of the bit `α i` at the
position `pos i`, and all other letters are common. Every finite reduced word occurs arbitrarily far out
in all the words, at the same place. -/
structure WordFamily where
  /-- The word `w(α)`. -/
  word : (ℕ → Bool) → Boundary
  /-- The position of the bit `α i`. -/
  pos : ℕ → ℕ
  pos_strictMono : StrictMono pos
  word_zero : ∀ α, word α 0 = bit false
  word_pos : ∀ α i, word α (pos i) = bit (α i)
  word_common : ∀ α β n, (∀ i, pos i ≠ n) → word α n = word β n
  occurs : ∀ v : List Letter, Reduced v → ∀ n, ∃ p, n ≤ p ∧
    ∀ α k, k < v.length → v[k]? = some (word α (p + k))

/-- **The construction** (Section 6.5): there is such a family with positions beyond any given bounds. -/
theorem exists_wordFamily (N : ℕ → ℕ) : ∃ F : WordFamily, ∀ i, N i ≤ F.pos i := by
  haveI : Nonempty {v : List Letter // Reduced v} := ⟨⟨[], List.isChain_nil⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat {v : List Letter // Reduced v}
  -- the block of stage `i` contains the word number `(unpair i).2`
  choose c hc hh hl hN hv using fun i => exists_block (e (Nat.unpair i).2).2 (N i)
  have hpos : ∀ i, len c (i + 1) = len c i + (c i).length + 1 := fun i => rfl
  refine ⟨{ word := fun α => ⟨letterAt c α, letterAt_reduced α hc hh hl⟩
            pos := fun i => len c i + (c i).length
            pos_strictMono := strictMono_nat_of_lt_succ fun i => ?_
            word_zero := fun α => ?_
            word_pos := fun α i => letterAt_bit c α i
            word_common := fun α β n hn => ?_
            occurs := fun v h n => ?_ }, fun i => (hN i).trans (Nat.le_add_left _ _)⟩
  · have h := hpos i
    omega
  · have h1 : 0 < (c 0).length := by
      rw [List.length_pos_iff]
      intro h
      have h2 := hh 0
      rw [h] at h2
      exact absurd h2 (by simp)
    have h2 := getElem?_block c α (i := 0) h1
    rw [← List.head?_eq_getElem?, hh 0] at h2
    exact (Option.some.inj h2).symm
  · obtain ⟨i, h1, h2⟩ := exists_stage c n
    have h3 : n ≠ len c i + (c i).length := fun h => hn i h.symm
    have h4 : n - len c i < (c i).length := by
      have h := hpos i
      omega
    have h5 := (getElem?_block c α h4).symm.trans (getElem?_block c β h4)
    rw [Nat.add_sub_cancel' h1] at h5
    exact Option.some.inj h5
  · obtain ⟨k, hk⟩ := he ⟨v, h⟩
    obtain ⟨s, t, hst⟩ := hv (Nat.pair n k)
    rw [Nat.unpair_pair, hk] at hst
    refine ⟨len c (Nat.pair n k) + s.length,
      ((Nat.left_le_pair n k).trans (le_len c _)).trans (Nat.le_add_right _ _), fun α m hm => ?_⟩
    have h1 : s.length + m < (c (Nat.pair n k)).length := by
      rw [← hst]
      simp only [List.length_append]
      omega
    have h2 := getElem?_block c α h1
    rw [← hst, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_append_left hm] at h2
    rw [h2, Nat.add_assoc]

namespace WordFamily

open Boundary

variable (F : WordFamily)

theorem continuous_word : Continuous F.word := by
  refine continuous_induced_rng.2 (continuous_pi fun n => ?_)
  by_cases h : ∃ i, F.pos i = n
  · obtain ⟨i, rfl⟩ := h
    have h1 : Continuous fun α : ℕ → Bool => bit (α i) :=
      (continuous_of_discreteTopology (f := bit)).comp (continuous_apply i)
    exact h1.congr fun α => (F.word_pos α i).symm
  · exact continuous_const.congr fun α =>
      F.word_common (fun _ => false) α n fun i hi => h ⟨i, hi⟩

variable {F}

theorem bit_eq {α β : ℕ → Bool} {i : ℕ} (h : F.word α (F.pos i) = F.word β (F.pos i)) :
    α i = β i := by
  rw [F.word_pos, F.word_pos] at h
  exact bit_injective h

theorem word_injective : Function.Injective F.word := fun _ _ h =>
  funext fun i => bit_eq (F := F) (congrArg (fun x : Boundary => x (F.pos i)) h)

/-- **No nonzero eventual shift** (Section 6.5). Suppose that the tails of two words of the family agree,
possibly two copies of the same word. The word `a^m b a^m` with `m` larger than the shift occurs far out in
the common part. If the tails start at different positions, the middle `b` in one word faces an `a` in the
other. -/
theorem no_shift {α β : ℕ → Bool} {c d : ℕ} (h : ∀ k, F.word β (d + k) = F.word α (c + k)) :
    c = d := by
  by_contra hcd
  let m := c + d + 1
  let v : List Letter := List.replicate m (bit false) ++ bit true :: List.replicate m (bit false)
  have hlen : v.length = 2 * m + 1 := by
    simp only [v, List.length_append, List.length_cons, List.length_replicate]
    omega
  have hred : Reduced v := by
    have h1 : ∀ x ∈ v, ∃ b, x = bit b := fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact ⟨_, List.eq_of_mem_replicate hx⟩
      · rcases List.mem_cons.1 hx with hx | hx
        · exact ⟨_, hx⟩
        · exact ⟨_, List.eq_of_mem_replicate hx⟩
    refine List.isChain_iff_getElem.2 fun i hi => ?_
    obtain ⟨b, hb⟩ := h1 _ (List.getElem_mem (l := v) (n := i) (by omega))
    obtain ⟨b', hb'⟩ := h1 _ (List.getElem_mem (l := v) (n := i + 1) hi)
    rw [hb, hb']
    exact bit_ne_bar_bit _ _
  have hmid : v[m]? = some (bit true) := by
    rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self,
      List.getElem?_cons_zero]
  have hside : ∀ i, i < 2 * m + 1 → i ≠ m → v[i]? = some (bit false) := fun i hi hne => by
    rcases Nat.lt_or_ge i m with h1 | h1
    · rw [List.getElem?_append_left (by simpa using h1), List.getElem?_replicate, if_pos h1]
    · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (n := i - m) (by omega)
      rw [List.getElem?_append_right (by simpa using h1), List.length_replicate, ht,
        List.getElem?_cons_succ, List.getElem?_replicate, if_pos (by omega)]
  obtain ⟨p, hp, h1⟩ := F.occurs v hred (c + d)
  have h2 := h1 α m (by omega)
  have h3 := h1 β (m + d - c) (by omega)
  have h4 := h (p + m - c)
  rw [show c + (p + m - c) = p + m by omega, show d + (p + m - c) = p + (m + d - c) by omega] at h4
  rw [hmid] at h2
  rw [hside _ (by omega) (by omega), h4, ← h2] at h3
  exact absurd (bit_injective (Option.some.inj h3)) (by decide)

/-- Cancellation between two words of the family replaces a prefix by a prefix of the same length, which is half
the length of the group element. -/
theorem exists_prefix {g : FreeGroup Bool} {α β : ℕ → Bool} (h : g • F.word α = F.word β) :
    ∃ c, g.norm = 2 * c ∧ g = pre (F.word β) c * (pre (F.word α) c)⁻¹ ∧
      ∀ n, c ≤ n → F.word β n = F.word α n := by
  obtain ⟨c, d, h1, h2, h3⟩ := cancellation g (F.word α)
  rw [h] at h2 h3
  obtain rfl := no_shift h3
  refine ⟨c, by omega, h2, fun n hn => ?_⟩
  have h4 := h3 (n - c)
  rwa [Nat.add_sub_cancel' hn] at h4

/-- **All points of the family are free** (Section 6.5). -/
theorem eq_one_of_smul_eq {g : FreeGroup Bool} {α : ℕ → Bool} (h : g • F.word α = F.word α) :
    g = 1 := by
  obtain ⟨c, _, h2, _⟩ := exists_prefix h
  rw [h2, mul_inv_cancel]

/-- **Two words lie in one orbit exactly when their bits agree eventually** (Section 6.5). -/
theorem orbit_iff {α β : ℕ → Bool} :
    (∃ g : FreeGroup Bool, g • F.word α = F.word β) ↔ ∃ n, ∀ k, n ≤ k → α k = β k := by
  constructor
  · rintro ⟨g, h⟩
    obtain ⟨c, _, _, h3⟩ := exists_prefix h
    exact ⟨c, fun k hk => (bit_eq (h3 _ (hk.trans (F.pos_strictMono.le_apply)))).symm⟩
  · rintro ⟨n, h⟩
    refine ⟨_, smul_of_tails (c := F.pos n) (d := F.pos n) fun k => ?_⟩
    by_cases h1 : ∃ i, F.pos i = F.pos n + k
    · obtain ⟨i, hi⟩ := h1
      have h2 : n ≤ i := F.pos_strictMono.le_iff_le.1 (by omega)
      rw [← hi, F.word_pos, F.word_pos, h i h2]
    · exact F.word_common _ _ _ fun i hi => h1 ⟨i, hi⟩

/-- **The length of the group element** (Section 6.5). If two different words of one orbit agree in their
first `i` bits, then a differing letter lies in the replaced prefix. So the element relating them, whose length
is twice the length of this prefix, has length at least `2 (pos i + 1)`. This is the paper's `2 N_{i+1}`. -/
theorem two_mul_le_norm {g : FreeGroup Bool} {α β : ℕ → Bool} {i : ℕ}
    (h : g • F.word α = F.word β) (hne : α ≠ β) (hi : ∀ k < i, α k = β k) :
    2 * (F.pos i + 1) ≤ g.norm := by
  obtain ⟨c, h1, _, h3⟩ := exists_prefix h
  obtain ⟨m, hm⟩ := Function.ne_iff.1 hne
  have h4 : i ≤ m := by
    by_contra h4
    exact hm (hi m (Nat.lt_of_not_le h4))
  have h5 : F.pos m < c := by
    by_contra h5
    exact hm (bit_eq (h3 _ (Nat.le_of_not_lt h5))).symm
  have h6 : F.pos i ≤ F.pos m := F.pos_strictMono.le_iff_le.2 h4
  omega

end WordFamily

end Paper1
