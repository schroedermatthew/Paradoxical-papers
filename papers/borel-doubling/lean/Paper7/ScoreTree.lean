import Mathlib.Tactic.Positivity
import Paper7.Score

/-!
# Paper 7, §15.5. From local scores to marked rooted types

The two predecessors of a vertex are represented by L and R. The arrows made
by the selector are represented separately. A full block requires every one of
its actual predecessor arrows to agree with the selector and its bottom
selected outputs to be positive. No global injectivity of the map to rooted
types is required.
-/

namespace Paper7.Scores

/-- Data in one completed physical tree. Selection commutes with taking rooted
types. Reversing the chosen color at a common endpoint recovers the start
when the two initial types coincide. -/
structure Tree (V τ : Type*) where
  L : V → V
  R : V → V
  distinct : ∀ x, L x ≠ R x
  select : V → V
  kind : V → τ
  step : τ → τ
  follows : ∀ x, step (kind x) = kind (select x)
  recover : ∀ {x y}, kind x = kind y → select x = select y → x = y
  load : V → Load
  mark : V → Bool
  meeting : ∀ x, select (L x) = x → select (R x) = x →
    0 < (load (L x)).flow → 0 < (load (R x)).flow →
    Meeting (load (L x)) (load (R x)) (load x) (mark x)

namespace Tree
variable {V τ : Type*} (T : Tree V τ)

/-- Full selected predecessor tree with positive bottom outputs. -/
def Full : ℕ → V → Prop
  | 0, x => 0 < (T.load x).flow
  | h + 1, x => T.select (T.L x) = x ∧ T.select (T.R x) = x ∧
      Full h (T.L x) ∧ Full h (T.R x)

/-- Physical depth does not refer to rooted types or to metric balls. -/
def Below : ℕ → V → V → Prop
  | 0, x, y => x = y
  | h + 1, x, y => Below h (T.L x) y ∨ Below h (T.R x) y

/-- The sum over one level, with each actual predecessor counted once. -/
def total (f : V → ℕ) : ℕ → V → ℕ
  | 0, x => f x
  | j + 1, x => total f j (T.L x) + total f j (T.R x)

def W (x : V) : ℕ := weight (T.load x).score
def M (x : V) : ℕ := (T.mark x).toNat

theorem score_high {n : ℕ} {x : V} (h : T.Full (n + 1) x) :
    2 ≤ (T.load x).score := by
  induction n generalizing x with
  | zero =>
    obtain ⟨hl, hr, ha, hb⟩ := h
    exact (T.meeting x hl hr ha hb).promote ha hb
  | succ n ih =>
    obtain ⟨hl, hr, ha, hb⟩ := h
    have h₁ := (score_two_iff _).mp (ih ha)
    have h₂ := (score_two_iff _).mp (ih hb)
    have h₃ : 0 < (T.load (T.L x)).flow := by unfold Load.flow; omega
    have h₄ : 0 < (T.load (T.R x)).flow := by unfold Load.flow; omega
    exact (T.meeting x hl hr h₃ h₄).promote h₃ h₄

/-- Sum (10) at a full interior level. Both denominators are cleared by 2^(j+1). -/
theorem level_bound {h j : ℕ} {x : V} (hf : T.Full h x) (hj : j + 2 ≤ h) :
    4 * 2^j + T.total T.W (j+1) x ≤
      2 * (T.total T.W j x + 5 * T.total T.M j x) := by
  induction j generalizing h x with
  | zero =>
    rcases h with _ | _ | h
    · omega
    · omega
    obtain ⟨hl, hr, ha, hb⟩ := hf
    have h₁ := T.score_high ha
    have h₂ := T.score_high hb
    have h₃ : 0 < (T.load (T.L x)).flow := by
      rw [score_two_iff] at h₁
      unfold Load.flow
      omega
    have h₄ : 0 < (T.load (T.R x)).flow := by
      rw [score_two_iff] at h₂
      unfold Load.flow
      omega
    simpa only [total, W, M, pow_zero, mul_one, add_assoc] using
      inequality10 (T.meeting x hl hr h₃ h₄) h₁ h₂
  | succ j ih =>
    cases h with
    | zero => omega
    | succ h =>
      obtain ⟨_, _, ha, hb⟩ := hf
      have hl := ih ha (by omega)
      have hr := ih hb (by omega)
      simp only [total, pow_succ] at hl hr ⊢
      omega

theorem total_weight_le (j : ℕ) (x : V) : T.total T.W j x ≤ 6 * 2^j := by
  induction j generalizing x with
  | zero => simpa [total, W] using weight_bound (T.load x).score
  | succ j ih =>
    rw [total, pow_succ]
    have := ih (T.L x)
    have := ih (T.R x)
    omega

/-- If every depth-r group is too small, integrality loses at least one unit
of five times the mark count in each of the 2^j groups at level j+r. -/
theorem missing_groups {h j r : ℕ} {x : V} (hf : T.Full h x) (hj : j+r ≤ h)
    (hsmall : ∀ y, T.Full r y → 5 * T.total T.M r y < 2 * 2^r) :
    5 * T.total T.M (j+r) x + 2^j ≤ 2 * 2^(j+r) := by
  have cut : ∀ {n : ℕ} {z : V}, T.Full n z → ∀ k ≤ n, T.Full k z := by
    intro n z hz
    induction n generalizing z with
    | zero =>
      intro k hk
      obtain rfl : k = 0 := by omega
      exact hz
    | succ n ih =>
      intro k hk
      cases k with
      | zero =>
        have hpos := (score_two_iff _).mp (T.score_high hz)
        rw [Full, Load.flow]
        omega
      | succ k =>
        obtain ⟨hl, hr, la, lb⟩ := hz
        exact ⟨hl, hr, ih la k (by omega), ih lb k (by omega)⟩
  induction j generalizing h x with
  | zero =>
    simp only [zero_add, pow_zero]
    exact hsmall x (cut hf r (by omega))
  | succ j ih =>
    cases h with
    | zero => omega
    | succ h =>
      obtain ⟨_, _, ha, hb⟩ := hf
      rw [Nat.succ_add, total, pow_succ, pow_succ]
      have hl := ih ha (by omega)
      have hr := ih hb (by omega)
      omega

/-- Summing (10) by levels. With every depth-r group too small, the mean
weight decreases by at least 1/2^r per generation. We multiply by 2^(j+r)
and thus carry out the exact telescoping argument in natural numbers. -/
theorem telescope {h r : ℕ} {x : V} (hf : T.Full h x)
    (hsmall : ∀ y, T.Full r y → 5 * T.total T.M r y < 2 * 2^r)
    (j : ℕ) (hj : j+r+1 ≤ h) :
    T.total T.W (j+r) x + j * 2^j ≤ T.total T.W r x * 2^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hl := T.level_bound (j := j+r) hf (by omega)
    have hg := T.missing_groups (j := j) hf (by omega) hsmall
    have hprev := ih (by omega)
    rw [Nat.succ_add, Nat.succ_eq_add_one (j+r), pow_succ, Nat.succ_mul, ← mul_assoc, ← mul_assoc]
    omega

/-- §15.5. A single full tree with the specified height contains a center whose
depth-r group has at least two fifths of its vertices marked. -/
theorem extract {r N : ℕ} {x : V} (hN : 6 * 2^r < N) (hf : T.Full (r+N+1) x) :
    ∃ y, T.Full r y ∧ 2 * 2^r ≤ 5 * T.total T.M r y := by
  by_contra! hsmall
  have h := T.telescope hf hsmall N (by omega)
  have bound : N * 2^N ≤ (6 * 2^r) * 2^N :=
    (Nat.le_add_left _ _).trans (h.trans (Nat.mul_le_mul_right _ (T.total_weight_le r x)))
  exact (Nat.not_lt_of_ge bound) (Nat.mul_lt_mul_of_pos_right hN (by positivity))

open Classical in
/-- Set of marked rooted types at actual depth r. -/
noncomputable def markedKinds : ℕ → V → Finset τ
  | 0, x => if T.mark x then {T.kind x} else ∅
  | r+1, x => markedKinds r (T.L x) ∪ markedKinds r (T.R x)

theorem mem_markedKinds {r : ℕ} {x : V} {t : τ} :
    t ∈ T.markedKinds r x ↔ ∃ y, T.Below r x y ∧ T.mark y = true ∧ T.kind y = t := by
  classical
  induction r generalizing x with
  | zero =>
    cases hm : T.mark x <;> simp [markedKinds, hm, Below]
    exact eq_comm
  | succ r ih =>
    rw [markedKinds, Finset.mem_union, ih, ih]
    simp only [Below]
    grind

/-- An equal rooted type gives the same selected color word. -/
theorem trace {r : ℕ} {x : V} {t : τ} (hf : T.Full r x)
    (ht : t ∈ T.markedKinds r x) : T.step^[r] t = T.kind x := by
  classical
  induction r generalizing x with
  | zero =>
    obtain ⟨y, hy, _, rfl⟩ := T.mem_markedKinds.mp ht
    change x = y at hy
    subst y
    rfl
  | succ r ih =>
    obtain ⟨hl, hr, ha, hb⟩ := hf
    rw [markedKinds, Finset.mem_union] at ht
    rw [Function.iterate_succ_apply']
    rcases ht with ht | ht
    · rw [ih ha ht, T.follows, hl]
    · rw [ih hb ht, T.follows, hr]

/-- §15.5. Selection and reversal ensure distinct marked types in a full
group. The equality holds even when unselected branches can have repeated types. -/
theorem markedKinds_card {r : ℕ} {x : V} (hf : T.Full r x) :
    (T.markedKinds r x).card = T.total T.M r x := by
  classical
  induction r generalizing x with
  | zero => cases hm : T.mark x <;> simp [markedKinds, hm, M, total]
  | succ r ih =>
    obtain ⟨hl, hr, ha, hb⟩ := hf
    have disj : Disjoint (T.markedKinds r (T.L x)) (T.markedKinds r (T.R x)) := by
      refine Finset.disjoint_left.mpr fun t ht ht' => ?_
      have he := (T.trace ha ht).symm.trans (T.trace hb ht')
      exact T.distinct x (T.recover he (hl.trans hr.symm))
    rw [markedKinds, Finset.card_union_of_disjoint disj, ih ha, ih hb, total]

/-- Proposition 6 from arbitrarily tall full blocks in a single physical tree.
The left side is the integer ceiling of 2 · 2^r / 5. -/
theorem two_fifths (blocks : ∀ h, ∃ x, T.Full h x) (r : ℕ) :
    ∃ y, (2 * 2^r + 4) / 5 ≤ (T.markedKinds r y).card := by
  let N := 6 * 2^r + 1
  obtain ⟨x, hx⟩ := blocks (r + N + 1)
  obtain ⟨y, hy, hbound⟩ := T.extract (r := r) (N := N) (by unfold N; omega) hx
  refine ⟨y, ?_⟩
  rw [T.markedKinds_card hy]
  omega

end Tree
end Paper7.Scores
