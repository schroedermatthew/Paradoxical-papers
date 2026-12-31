import Paper4.MacroWalk

/-!
# Paper 4: walks from a mark in the second limit (Sections 9.5 and 9.6)

A walk of forced choices from a mark determines the mark from its end: we go back a number `n` of B edges, and this number depends
only on the end. We also record the angle of the C edges at the end of the walk.
-/

namespace Paper4

open scoped RealInnerProductSpace

local notation "𝔽" => EuclideanSpace ℝ (Fin 4)

section Back

theorem refR_zpow_succ (n : ℤ) (z : 𝔽) : (refR ^ (n + 1)) z = refR ((refR ^ n) z) := by
  rw [zpow_add_one, ← zpow_one_add_comm]
  rfl
where
  zpow_one_add_comm {n : ℤ} : refR * refR ^ n = refR ^ n * refR := (Commute.self_zpow refR n).eq

theorem refR_zpow_zero (z : 𝔽) : (refR ^ (0 : ℤ)) z = z := by
  rw [zpow_zero]
  rfl

/-- A mark lies `n` steps from `z` along B edges. -/
structure MarkBack (z : 𝔽) (n : ℤ) : Prop where
  mark : AtMark ((refR ^ n) z)
  neg : ∀ p : ℤ, n < p → p ≤ 0 → ⟪(refR ^ p) z, refW⟫ ≤ 0
  pos : ∀ p : ℤ, 0 < p → p ≤ n → ⟪(refR ^ p) z, refW⟫ ≤ 0

variable {z : 𝔽} {n n' : ℤ}

theorem MarkBack.lt_absurd (hz : z ≠ 0) (h : MarkBack z n) (h' : MarkBack z n') : ¬n < n' := by
  intro hn
  obtain ⟨l, hl⟩ : ∃ l : ℕ, n' = n + l := ⟨(n' - n).toNat, by omega⟩
  have h1 := refR_no_run (x := fun i => (refR ^ (n + i)) z) (l := l) (by omega)
    (fun i _ => by
      push_cast
      rw [← add_assoc, refR_zpow_succ])
    (fun i hi => by
      rcases le_or_gt (n + ((i + 1 : ℕ) : ℤ)) 0 with h2 | h2
      · exact h.neg _ (by push_cast; omega) h2
      · exact h'.pos _ h2 (by push_cast; omega))
    (by simpa using h.mark) (by rw [← hl]; exact h'.mark)
  exact hz ((map_eq_zero_iff _ (refR ^ (n + ((0 : ℕ) : ℤ))).injective).1 h1)

/-- The number of B edges depends only on the end of the walk. -/
theorem MarkBack.unique (hz : z ≠ 0) (h : MarkBack z n) (h' : MarkBack z n') : n = n' :=
  le_antisymm (not_lt.1 (h'.lt_absurd hz h)) (not_lt.1 (h.lt_absurd hz h'))

/-- No walk leads from a mark to the point before a triple zero in the orbit. -/
theorem AtTriple.no_markBack {y : 𝔽} (h : AtTriple (refR y)) (hy : MarkBack y n) : False := by
  have h1 : (refR ^ (1 : ℤ)) y = refR y := by rw [zpow_one]
  rcases le_or_gt 1 n with hn | hn
  · have h2 := hy.pos 1 one_pos hn
    rw [h1] at h2
    exact absurd h2 (not_le.2 h.above)
  · have hy0 : y ≠ 0 := by
      rintro rfl
      have h2 := h.2.2.2
      simp at h2
    by_cases hn5 : n ≤ -5
    · refine hy0 ?_
      have h2 := refR_no_five (x := fun i => (refR ^ (n + i)) y) (fun i _ => by
          push_cast
          rw [← add_assoc, refR_zpow_succ]) fun i hi => hy.neg _ (by push_cast; omega) (by push_cast; omega)
      exact (map_eq_zero_iff _ (refR ^ (n + ((0 : ℕ) : ℤ))).injective).1 h2
    · have h2 : (refR ^ (n + (((1 - n).toNat : ℕ) : ℤ))) y = refR y := by
        rw [show n + (((1 - n).toNat : ℕ) : ℤ) = 1 by omega, h1]
      exact AtTriple.not_atMark (x := fun i => (refR ^ (n + i)) y) (l := (1 - n).toNat) (by omega) (by omega) (fun i _ => by
        push_cast
        rw [← add_assoc, refR_zpow_succ]) (by
        change AtTriple ((refR ^ (n + (((1 - n).toNat : ℕ) : ℤ))) y)
        rw [h2]
        exact h) (by simpa using hy.mark)

end Back

/-- A walk from a mark in the second limit. -/
structure MacroStart (l : ℕ) (k : ℕ → Kind) (Z : ℕ → 𝔽) : Prop extends MacroWalk l k Z where
  start : AtMark (Z 0)
  no_fwd : 0 < l → ∀ c, k 0 ≠ .fwd c
  enter : 0 < l → ∀ c, k 0 = .bwd c → AtTriple (Z 0)

namespace MacroStart

variable {l : ℕ} {k : ℕ → Kind} {Z : ℕ → 𝔽} (h : MacroStart l k Z)
include h

/-- **The form of a walk from a mark.** Either it follows C edges against their direction, or it starts with B edges and goes on
along C edges with one label. -/
theorem cases : (∀ i < l, ∃ c, k i = .bwd c) ∨ ∃ j, 0 < j ∧ j ≤ l ∧ ((∀ i < j, k i = .up) ∨ ∀ i < j, k i = .down) ∧
    (∃ c, ∀ i, j ≤ i → i < l → k i = .fwd c) ∧ ¬AtTriple (Z 0) := by
  classical
  by_cases hB : ∃ i, i < l ∧ (k i).isB = true
  · right
    -- the walk starts with a B edge
    obtain ⟨p, ⟨hp1, hp2⟩, hpmin⟩ : ∃ p, (p < l ∧ (k p).isB = true) ∧ ∀ i < p, (k i).isB = false := by
      refine ⟨Nat.find hB, Nat.find_spec hB, fun i h1 => ?_⟩
      have h3 := Nat.find_min hB h1
      have h4 := (Nat.find_spec hB).1
      by_contra h5
      exact h3 ⟨by omega, by simpa using h5⟩
    have hZp : Z p = Z 0 := h.const (Nat.zero_le _) hp1.le fun i _ h1 => hpmin i h1
    have hnot : ¬AtTriple (Z 0) := by
      intro h1
      rcases Kind.eq_of_isB hp2 with h2 | h2
      · obtain ⟨h3, h4⟩ := h.up p hp1 h2
        rw [h3, hZp] at h4
        exact absurd h4 (not_le.2 h1.above_next)
      · obtain ⟨h3, h4⟩ := h.down p hp1 h2
        rw [hZp] at h4
        exact absurd h4 (not_le.2 h1.above)
    have hp0 : p = 0 := by
      by_contra h1
      rcases Kind.eq_of_not_isB (hpmin 0 (by omega)) with ⟨c, h2⟩ | ⟨c, h2⟩
      · exact h.no_fwd (by omega) c h2
      · exact hnot (h.enter (by omega) c h2)
    subst hp0
    -- the end of the B edges
    have hex : ∃ c, 0 < c ∧ c ≤ l ∧ (c = l ∨ (k c).isB = false) := ⟨l, hp1, le_rfl, Or.inl rfl⟩
    obtain ⟨j, ⟨hj1, hj2, hj3⟩, hjmin⟩ : ∃ c, (0 < c ∧ c ≤ l ∧ (c = l ∨ (k c).isB = false)) ∧ ∀ i < c, (k i).isB = true := by
      refine ⟨Nat.find hex, Nat.find_spec hex, fun i h2 => ?_⟩
      rcases Nat.eq_zero_or_pos i with rfl | h1
      · exact hp2
      have h3 := Nat.find_min hex h2
      have h4 := (Nat.find_spec hex).2.1
      by_contra h5
      exact h3 ⟨h1, by omega, Or.inr (by simpa using h5)⟩
    have hjnot : ¬AtMark (Z j) := fun h1 => h.no_run hj1 hj2 (fun i _ h2 => hjmin i h2) h.start h1
    refine ⟨j, hj1, hj2, ?_, ?_, hnot⟩
    · rcases h.direction hj1 hj2 fun i _ h2 => hjmin i h2 with h1 | h1
      · exact Or.inl fun i hi => h1 i (Nat.zero_le _) hi
      · exact Or.inr fun i hi => h1 i (Nat.zero_le _) hi
    rcases hj3 with rfl | hj3
    · exact ⟨true, fun i h1 h2 => absurd h2 (not_lt.2 h1)⟩
    rcases hj2.eq_or_lt with rfl | hjl
    · exact ⟨true, fun i h1 h2 => absurd h2 (not_lt.2 h1)⟩
    -- no more B edges
    have hC : ∀ i, j ≤ i → i < l → (k i).isB = false := by
      by_contra hcon
      push Not at hcon
      have hex' : ∃ q, j < q ∧ q < l ∧ (k q).isB = true := by
        obtain ⟨q, h1, h2, h3⟩ := hcon
        refine ⟨q, lt_of_le_of_ne h1 ?_, h2, by simpa using h3⟩
        rintro rfl
        exact h3 hj3
      obtain ⟨q, ⟨hq1, hq2, hq3⟩, hqmin⟩ : ∃ q, (j < q ∧ q < l ∧ (k q).isB = true) ∧ ∀ i, j < i → i < q → (k i).isB = false := by
        refine ⟨Nat.find hex', Nat.find_spec hex', fun i h1 h2 => ?_⟩
        have h3 := Nat.find_min hex' h2
        have h4 := (Nat.find_spec hex').2.1
        by_contra h5
        exact h3 ⟨h1, by omega, by simpa using h5⟩
      have h1 := h.pin (p := j - 1) (q := q) (by omega) hq2 (hjmin _ (by omega)) hq3 fun i h1 h2 => by
        rcases (show j ≤ i by omega).eq_or_lt with rfl | h3
        · exact hj3
        · exact hqmin i h3 h2
      rw [Nat.sub_add_cancel hj1] at h1
      exact hjnot h1
    have hconst : ∀ i, j ≤ i → i ≤ l → Z i = Z j := fun i h1 h2 => h.const h1 h2 fun q h3 h4 => hC q h3 (by omega)
    rcases Kind.eq_of_not_isB hj3 with ⟨c, h1⟩ | ⟨c, h1⟩
    · refine ⟨c, fun i hi => ?_⟩
      induction i, hi using Nat.le_induction with
      | base => intro _; exact h1
      | succ i hi ih =>
        intro hil
        by_contra h2
        have h3 := h.pin_turn i hil c (ih (by omega)) (hC _ (by omega) hil) h2
        rw [hconst i hi (by omega)] at h3
        exact hjnot h3
    · have h2 := h.pin_start (j - 1) (by omega) (hjmin _ (by omega)) c (by rwa [Nat.sub_add_cancel hj1])
      rw [Nat.sub_add_cancel hj1] at h2
      exact absurd h2 hjnot
  · left
    push Not at hB
    have hC : ∀ i, 0 ≤ i → i < l → (k i).isB = false := fun i _ hi => by simpa using hB i hi
    intro i hi
    refine h.bwd_of_bwd (u := 0) le_rfl hC ?_ i (Nat.zero_le _) hi
    rcases Kind.eq_of_not_isB (hC 0 le_rfl (by omega)) with ⟨c, h1⟩ | h1
    · exact absurd h1 (h.no_fwd (by omega) c)
    · exact h1

end MacroStart

/-- What a walk from a mark tells about its kinds: `n` counts the B edges, and `σ` is the angle of the C edges at its end. -/
def StartForm (l : ℕ) (k : ℕ → Kind) (n : ℤ) (σ : ℝ) : Prop :=
  (n = 0 ∧ ∀ i < l, ∃ c, k i = .bwd c) ∨
    n ≠ 0 ∧ ∃ j c, j ≤ l ∧ (∀ i, j ≤ i → i < l → k i = .fwd c) ∧ σ = ((l - j : ℕ) : ℝ) * unitC c

theorem turn4_neg_apply (a : ℝ) (x : 𝔽) : turn4 (-a) (turn4 a x) = x := by rw [← turn4_add, neg_add_cancel, turn4_zero]

private def unitCz (c : Bool) : ℤ := cond c 2 (-3)

private theorem unitCz_cast (c : Bool) : (unitCz c : ℝ) = unitC c := by
  cases c <;> simp [unitCz, unitC]

private theorem abs_sum_unitCz_le (c : ℕ → Bool) (l : ℕ) :
    |∑ i ∈ Finset.range l, unitCz (c i)| ≤ 3 * (l : ℤ) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ]
    refine (abs_add_le _ _).trans ?_
    have hc : |unitCz (c l)| ≤ 3 := by cases c l <;> decide
    omega

/-- **The mark from the end of the walk (66).** At most four B steps and at most 23 C steps contribute to the two exponents. -/
theorem MacroStart.form {l : ℕ} {k : ℕ → Kind} {Z : ℕ → 𝔽} (h : MacroStart l k Z) :
    ∃ (n : ℤ) (σ : ℝ), |n| ≤ 4 ∧ (∃ b : ℤ, σ = b ∧ |b| ≤ 69) ∧
      MarkBack (Z l) n ∧ StartForm l k n σ ∧ (n ≠ 0 → ¬AtTriple ((refR ^ n) (Z l))) ∧
      ∀ γ r X sh, ExactWalk γ r l k X sh → X 0 = (refR ^ n) (turn4 (γ * σ) (X l)) := by
  rcases h.cases with hC | ⟨j, hj1, hj2, hB, ⟨c, hc⟩, hnot⟩
  · -- no B edges
    choose! c hc using hC
    have hZ : Z l = Z 0 := h.const (Nat.zero_le _) le_rfl fun i _ hi => by rw [hc i hi]; rfl
    have hb : l ≤ 23 := by
      by_contra! he
      exact (h.short 0 (by omega)).2 fun i hi => ⟨c (0 + i), hc _ (by omega)⟩
    have hb' : ∃ b : ℤ, -∑ i ∈ Finset.range l, unitC (c i) = (b : ℝ) ∧ |b| ≤ 69 := by
      refine ⟨-∑ i ∈ Finset.range l, unitCz (c i), ?_, ?_⟩
      · simp [Int.cast_sum, unitCz_cast]
      · rw [abs_neg]
        exact (abs_sum_unitCz_le c l).trans (by omega)
    refine ⟨0, -∑ i ∈ Finset.range l, unitC (c i), by decide, hb',
      ⟨?_, fun p h1 h2 => by omega, fun p h1 h2 => by omega⟩,
      Or.inl ⟨rfl, fun i hi => ⟨c i, hc i hi⟩⟩, fun h1 => absurd rfl h1, fun γ r X sh hX => ?_⟩
    · rw [refR_zpow_zero, hZ]
      exact h.start
    · have key : ∀ i ≤ l, X i = turn4 (γ * ∑ q ∈ Finset.range i, unitC (c q)) (X 0) := by
        intro i
        induction i with
        | zero => intro _; rw [Finset.sum_range_zero, mul_zero, turn4_zero]
        | succ i ih =>
          intro hi
          rw [(hX.bwd i hi (c i) (hc i hi)).1, ih (by omega), ← turn4_add, Finset.sum_range_succ]
          congr 2
          ring
      rw [refR_zpow_zero, key l le_rfl, mul_neg, turn4_neg_apply]
  · -- B edges first
    have hZ : Z l = Z j := h.const hj2 le_rfl fun i h1 h2 => by rw [hc i h1 h2]; rfl
    have hend : ∀ γ r X sh, ExactWalk γ r l k X sh → X j = turn4 (γ * (((l - j : ℕ) : ℝ) * unitC c)) (X l) := by
      intro γ r X sh hX
      have key : ∀ n, j + n ≤ l → X j = turn4 (γ * ((n : ℝ) * unitC c)) (X (j + n)) := by
        intro n
        induction n with
        | zero => intro _; rw [Nat.cast_zero, zero_mul, mul_zero, turn4_zero, add_zero]
        | succ n ih =>
          intro hn
          rw [ih (by omega), (hX.fwd (j + n) (by omega) c (hc _ (by omega) (by omega))).1, ← turn4_add]
          push_cast
          congr 2
          ring
      have h1 := key (l - j) (by omega)
      rwa [Nat.add_sub_cancel' hj2] at h1
    have hj : j ≤ 4 := by
      by_contra! he
      obtain ⟨i, _, hi, heq⟩ := h.no_five (u := 0) (by omega)
      rcases hB with hB | hB <;> rw [hB i (by omega)] at heq <;> contradiction
    have hf : l - j ≤ 23 := by
      by_contra! he
      exact (h.short j (by omega)).1 fun i hi => ⟨c, hc _ (by omega) (by omega)⟩
    have hf' : ∃ b : ℤ, ((l - j : ℕ) : ℝ) * unitC c = (b : ℝ) ∧ |b| ≤ 69 := by
      refine ⟨((l - j : ℕ) : ℤ) * unitCz c, ?_, ?_⟩
      · simp [unitCz_cast]
      · cases c <;> simp only [unitCz, Bool.cond_true, Bool.cond_false, abs_le] <;> constructor <;> omega
    rcases hB with hB | hB
    · have hup : ∀ i ≤ j, Z i = (refR ^ (i : ℤ)) (Z 0) := by
        intro i
        induction i with
        | zero => intro _; rw [Nat.cast_zero, refR_zpow_zero]
        | succ i ih =>
          intro hi
          rw [(h.up i (by omega) (hB i (by omega))).1, ih (by omega), ← refR_zpow_succ]
          push_cast
          rfl
      have hZ0 : ∀ p : ℤ, (refR ^ p) (Z l) = (refR ^ (p + j)) (Z 0) := fun p => by
        rw [hZ, hup j le_rfl, zpow_add]
        rfl
      refine ⟨-j, ((l - j : ℕ) : ℝ) * unitC c, by rw [abs_le]; constructor <;> omega, hf',
        ⟨?_, fun p h1 h2 => ?_, fun p h1 h2 => by omega⟩,
        Or.inr ⟨by omega, j, c, hj2, hc, rfl⟩, fun _ => ?_, fun γ r X sh hX => ?_⟩
      · rw [hZ0, neg_add_cancel, refR_zpow_zero]
        exact h.start
      · obtain ⟨i, hi⟩ : ∃ i : ℕ, p + j = i + 1 := ⟨(p + j - 1).toNat, by omega⟩
        have h3 := (h.up i (by omega) (hB i (by omega))).2
        rw [hup (i + 1) (by omega)] at h3
        rw [hZ0, hi]
        exact_mod_cast h3
      · rw [hZ0, neg_add_cancel, refR_zpow_zero]
        exact hnot
      · rw [← hend γ r X sh hX]
        have h1 : ∀ i ≤ j, X i = (refR ^ (i : ℤ)) (X 0) := by
          intro i
          induction i with
          | zero => intro _; rw [Nat.cast_zero, refR_zpow_zero]
          | succ i ih =>
            intro hi
            rw [(hX.up i (by omega) (hB i (by omega))).1, ih (by omega), ← refR_zpow_succ]
            push_cast
            rfl
        rw [h1 j le_rfl]
        change X 0 = (refR ^ (-(j : ℤ)) * refR ^ (j : ℤ)) (X 0)
        rw [← zpow_add, neg_add_cancel, refR_zpow_zero]
    · have hdown : ∀ i ≤ j, Z (j - i) = (refR ^ (i : ℤ)) (Z j) := by
        intro i
        induction i with
        | zero => intro _; rw [Nat.cast_zero, refR_zpow_zero, Nat.sub_zero]
        | succ i ih =>
          intro hi
          have h1 := (h.down (j - (i + 1)) (by omega) (hB _ (by omega))).1
          rw [show j - (i + 1) + 1 = j - i by omega] at h1
          rw [h1, ih (by omega), ← refR_zpow_succ]
          push_cast
          rfl
      have hZ0 : (refR ^ (j : ℤ)) (Z l) = Z 0 := by rw [hZ, ← hdown j le_rfl, Nat.sub_self]
      refine ⟨j, ((l - j : ℕ) : ℝ) * unitC c, by rw [abs_le]; constructor <;> omega, hf',
        ⟨?_, fun p h1 h2 => by omega, fun p h1 h2 => ?_⟩,
        Or.inr ⟨by omega, j, c, hj2, hc, rfl⟩, fun _ => ?_, fun γ r X sh hX => ?_⟩
      · rw [hZ0]
        exact h.start
      · obtain ⟨i, hi⟩ : ∃ i : ℕ, p = i := ⟨p.toNat, by omega⟩
        have h3 := (h.down (j - i) (by omega) (hB _ (by omega))).2
        rw [hdown i (by omega), ← hZ, ← hi] at h3
        exact h3
      · rw [hZ0]
        exact hnot
      · rw [← hend γ r X sh hX]
        have h1 : ∀ i ≤ j, X (j - i) = (refR ^ (i : ℤ)) (X j) := by
          intro i
          induction i with
          | zero => intro _; rw [Nat.cast_zero, refR_zpow_zero, Nat.sub_zero]
          | succ i ih =>
            intro hi
            have h1 := (hX.down (j - (i + 1)) (by omega) (hB _ (by omega))).1
            rw [show j - (i + 1) + 1 = j - i by omega] at h1
            rw [h1, ih (by omega), ← refR_zpow_succ]
            push_cast
            rfl
        rw [← h1 j le_rfl, Nat.sub_self]

end Paper4
