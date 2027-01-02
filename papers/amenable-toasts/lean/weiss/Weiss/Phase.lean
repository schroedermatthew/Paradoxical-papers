import FOne.Base
import Mathlib.MeasureTheory.Function.Floor

/-! # Recurrence and synchronized slot selection

We extend the cumulative values by a maximum of one-sided cones.
The supremum of the finite backward recursions gives the least solution.
Shifts by zero and one half, combined with three adjacent offsets, suffice for rounding.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise

namespace Weiss
variable {X : Type*} [MeasurableSpace X]

/-- The shift of the floor function and the offset encoded by 0, 1, 2. -/
abbrev PhaseIndex := Bool × Fin 3

/-- Integer samples of the cumulative functions from Section 6. Only spatial
control along the increasing relations is needed. Dates start at zero. -/
structure PhaseData (Q K : ℕ → ℕ) (R : ℕ → X → X → Prop)
    (F : ℕ → X → ℕ → ℝ) : Prop where
  pos : ∀ n, 1 ≤ Q n
  next : ∀ n, Q n = K (n + 1) + 1
  inc : ∀ n x y, R n x y → R (n + 1) x y
  meas : ∀ n s, s ≤ Q n → Measurable (fun x => F n x s)
  zero : ∀ n x, F n x 0 = 0
  bounds : ∀ n x s, s ≤ Q n → 0 ≤ F n x s ∧ F n x s ≤ (K n : ℝ)
  step : ∀ n x s, s < Q n →
    0 ≤ F n x (s + 1) - F n x s ∧ F n x (s + 1) - F n x s ≤ 1
  space : ∀ n x y, R n x y → ∀ s, s ≤ Q n →
    |F n x s - F n y s| ≤ 1 / (2 ^ (n + 6) : ℝ)

/-- At arbitrarily late dates one candidate is constant on the specified
neighborhood and selects a slot with increment less than one at its center. -/
def PhaseSlots (Q : ℕ → ℕ) (R : ℕ → X → X → Prop)
    (F : ℕ → X → ℕ → ℝ) : Prop :=
  ∃ f : ℕ → PhaseIndex → X → ℕ,
    (∀ n c, Measurable (f n c)) ∧
    (∀ n c x, 1 ≤ f n c x ∧ f n c x ≤ Q n) ∧
    ∀ x m, ∃ n ≥ m, ∃ c : PhaseIndex,
      F n x (f n c x) - F n x (f n c x - 1) < 1 ∧
      ∀ y, R n x y → f n c y = f n c x

namespace Phase

/-- The smallest nondecreasing 1-Lipschitz extension on the row interval.
Only the values at integer endpoints and the Lipschitz bounds will matter. -/
def extend (q : ℕ) (a : ℕ → ℝ) (u : ℝ) : ℝ :=
  ⨆ i : Fin (q + 1), a i - max ((i.val : ℝ) - u) 0

variable {q : ℕ} {a b : ℕ → ℝ} {u v : ℝ}

theorem cone_le (a : ℕ → ℝ) (u : ℝ) {i : ℕ} (hi : i ≤ q) :
    a i - max ((i : ℝ) - u) 0 ≤ extend q a u :=
  le_ciSup (f := fun j : Fin (q + 1) => a j - max ((j.val : ℝ) - u) 0)
    (Set.finite_range _).bddAbove ⟨i, Nat.lt_succ_of_le hi⟩

/-- Compare two rows at possibly different arguments. -/
theorem extend_le_add {ε δ : ℝ} (hab : ∀ i ≤ q, a i ≤ b i + ε)
    (hd : 0 ≤ δ) (huv : u ≤ v + δ) :
    extend q a u ≤ extend q b v + ε + δ := by
  apply ciSup_le
  intro i
  have hi : i.val ≤ q := Nat.le_of_lt_succ i.isLt
  have hm : max ((i.val : ℝ) - v) 0 ≤ max ((i.val : ℝ) - u) 0 + δ := by
    apply max_le
    · linarith [le_max_left ((i.val : ℝ) - u) 0]
    · exact add_nonneg (le_max_right _ _) hd
  linarith [cone_le b v hi, hab i.val hi]

theorem extend_mono (q : ℕ) (a : ℕ → ℝ) : Monotone (extend q a) := by
  intro u v huv
  simpa using extend_le_add (q := q) (a := a) (b := a) (ε := 0)
    (fun i _ => by simp) (le_refl (0 : ℝ)) (by simpa using huv : u ≤ v + 0)

theorem extend_diff (q : ℕ) (a : ℕ → ℝ) (huv : u ≤ v) :
    extend q a v - extend q a u ≤ v - u := by
  have := extend_le_add (q := q) (a := a) (b := a) (ε := 0)
    (fun _ _ => by simp) (sub_nonneg.mpr huv) (show v ≤ u + (v - u) by linarith)
  linarith

variable {Q K : ℕ → ℕ} {R : ℕ → X → X → Prop} {F : ℕ → X → ℕ → ℝ}

theorem row_diff (h : PhaseData Q K R F) (n : ℕ) (x : X) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ Q n) :
    F n x i ≤ F n x j ∧ F n x j - F n x i ≤ (j : ℝ) - i := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    have h₁ := ih (by omega)
    have h₂ := h.step n x j hj
    rw [Nat.cast_succ]
    constructor <;> linarith

theorem extend_nat (h : PhaseData Q K R F) (n : ℕ) (x : X) {j : ℕ}
    (hj : j ≤ Q n) : extend (Q n) (F n x) j = F n x j := by
  apply le_antisymm
  · apply ciSup_le
    intro i
    rcases le_total i.val j with hij | hji
    · exact le_trans (sub_le_self _ (le_max_right _ _)) (row_diff h n x hij hj).1
    · have hi : i.val ≤ Q n := Nat.le_of_lt_succ i.isLt
      linarith [(row_diff h n x hji hi).2, le_max_left ((i.val : ℝ) - j) 0]
  · simpa using cone_le (F n x) (j : ℝ) hj

theorem extend_bounds (h : PhaseData Q K R F) (n : ℕ) (x : X) (hu : 0 ≤ u) :
    0 ≤ extend (Q n) (F n x) u ∧ extend (Q n) (F n x) u ≤ K n := by
  constructor
  · simpa [h.zero, max_eq_right (neg_nonpos.mpr hu)] using
      cone_le (F n x) u (Nat.zero_le (Q n))
  · apply ciSup_le
    intro i
    exact le_trans (sub_le_self _ (le_max_right _ _))
      (h.bounds n x i (Nat.le_of_lt_succ i.isLt)).2

/-- Start with zero at depth zero. All positive depths give values at least one. -/
def iter (Q : ℕ → ℕ) (F : ℕ → X → ℕ → ℝ) : ℕ → ℕ → X → ℝ
  | 0, _, _ => 0
  | d + 1, n, x => 1 + extend (Q (n + 1)) (F (n + 1) x) (iter Q F d (n + 1) x)

def phase (Q : ℕ → ℕ) (F : ℕ → X → ℕ → ℝ) (n : ℕ) (x : X) : ℝ :=
  ⨆ d, iter Q F d n x

theorem iter_bounds (h : PhaseData Q K R F) (d n : ℕ) (x : X) :
    0 ≤ iter Q F d n x ∧ iter Q F d n x ≤ Q n := by
  induction d generalizing n with
  | zero => simp [iter]
  | succ d ih =>
    rw [iter]
    have he := extend_bounds h (n + 1) x (ih (n + 1)).1
    have hq : (Q n : ℝ) = K (n + 1) + (1 : ℝ) := by exact_mod_cast h.next n
    constructor <;> linarith

theorem iter_le_phase (h : PhaseData Q K R F) (d n : ℕ) (x : X) :
    iter Q F d n x ≤ phase Q F n x := by
  apply le_ciSup _ d
  exact ⟨(Q n : ℝ), by rintro _ ⟨j, rfl⟩; exact (iter_bounds h j n x).2⟩

theorem phase_bounds (h : PhaseData Q K R F) (n : ℕ) (x : X) :
    1 ≤ phase Q F n x ∧ phase Q F n x ≤ Q n := by
  constructor
  · refine le_trans ?_ (iter_le_phase h 1 n x)
    rw [iter, iter]
    exact le_add_of_nonneg_right (extend_bounds h _ _ le_rfl).1
  · exact ciSup_le fun d => (iter_bounds h d n x).2

theorem measurable_phase (h : PhaseData Q K R F) (n : ℕ) :
    Measurable (phase Q F n) := by
  apply Measurable.iSup
  intro d
  induction d generalizing n with
  | zero => exact measurable_const
  | succ d ih =>
    apply Measurable.add measurable_const
    apply Measurable.iSup
    intro i
    exact (h.meas (n + 1) i (Nat.le_of_lt_succ i.isLt)).sub
      ((measurable_const.sub (ih (n + 1))).max measurable_const)

/-- The supremum solves the recurrence. For the reverse inequality the
1-Lipschitz estimate bounds the discrepancy by the gap to each iterate. -/
theorem phase_eq (h : PhaseData Q K R F) (n : ℕ) (x : X) :
    phase Q F n x =
      1 + extend (Q (n + 1)) (F (n + 1) x) (phase Q F (n + 1) x) := by
  apply le_antisymm
  · apply ciSup_le
    rintro (_ | d)
    · have hp := (phase_bounds h (n + 1) x).1
      rw [iter]
      exact add_nonneg zero_le_one (extend_bounds h _ _ (zero_le_one.trans hp)).1
    · rw [iter]
      exact add_le_add_right (extend_mono _ _ (iter_le_phase h d _ x)) _
  · let p := phase Q F (n + 1) x
    let w := 1 + extend (Q (n + 1)) (F (n + 1) x) p
    have hb : p ≤ p + phase Q F n x - w := by
      apply ciSup_le
      intro d
      have h₁ : iter Q F d (n + 1) x ≤ p := iter_le_phase h d _ x
      have h₂ := iter_le_phase h (d + 1) n x
      rw [iter] at h₂
      have h₃ := extend_diff (Q (n + 1)) (F (n + 1) x) h₁
      dsimp only [w]
      linarith
    change w ≤ phase Q F n x
    linarith

omit [MeasurableSpace X] in
/-- Minimality holds on every tail, even for nonnegative supersolutions. -/
theorem phase_le {x : X} {m : ℕ} {g : ℕ → ℝ} (h₀ : ∀ n ≥ m, 0 ≤ g n)
    (hg : ∀ n ≥ m, 1 + extend (Q (n + 1)) (F (n + 1) x) (g (n + 1)) ≤ g n)
    (n : ℕ) (hn : m ≤ n) : phase Q F n x ≤ g n := by
  apply ciSup_le
  intro d
  induction d generalizing n with
  | zero => exact h₀ n hn
  | succ d ih =>
    rw [iter]
    exact le_trans (add_le_add_right (extend_mono _ _ (ih (n + 1) (by omega))) _) (hg n hn)

/-- Otherwise subtracting one on the tail gives a smaller supersolution. -/
theorem recurrent (h : PhaseData Q K R F) (x : X) (m : ℕ) :
    ∃ n ≥ m, extend (Q n) (F n x) (phase Q F n x) -
      extend (Q n) (F n x) (phase Q F n x - 1) < 1 := by
  by_contra! hf
  have h₀ : ∀ n ≥ m, 0 ≤ phase Q F n x - 1 :=
    fun n _ => sub_nonneg.mpr (phase_bounds h n x).1
  have hg : ∀ n ≥ m, 1 + extend (Q (n + 1)) (F (n + 1) x)
      (phase Q F (n + 1) x - 1) ≤ phase Q F n x - 1 := by
    intro n hn
    linarith [hf (n + 1) (by omega), phase_eq h n x]
  have := phase_le (g := fun n => phase Q F n x - 1) h₀ hg m le_rfl
  linarith

private theorem extend_close {ε : ℝ} (hab : ∀ i ≤ q, |a i - b i| ≤ ε)
    (huv : |u - v| ≤ ε) : |extend q a u - extend q b v| ≤ ε + ε := by
  have he := (abs_nonneg _).trans huv
  rw [abs_sub_le_iff] at huv ⊢
  constructor
  · have hb := extend_le_add (q := q) (a := a) (b := b) (ε := ε)
      (fun i hi => by linarith [(abs_le.mp (hab i hi)).2]) he
      (show u ≤ v + ε by linarith)
    linarith
  · have hb := extend_le_add (q := q) (a := b) (b := a) (ε := ε)
      (fun i hi => by linarith [(abs_le.mp (hab i hi)).1]) he
      (show v ≤ u + ε by linarith)
    linarith

theorem iter_close (h : PhaseData Q K R F) (d n : ℕ) {x y : X} (hxy : R n x y) :
    |iter Q F d n x - iter Q F d n y| ≤ 1 / (2 ^ (n + 6) : ℝ) := by
  induction d generalizing n with
  | zero => simp [iter]
  | succ d ih =>
    have hr := h.inc n x y hxy
    rw [iter, iter, add_sub_add_left_eq_sub]
    refine (extend_close (h.space _ _ _ hr) (ih _ hr)).trans ?_
    rw [show n + 1 + 6 = n + 6 + 1 by omega, pow_succ]
    simp only [div_mul_eq_div_div]
    linarith

theorem phase_close (h : PhaseData Q K R F) (n : ℕ) {x y : X} (hxy : R n x y) :
    |phase Q F n x - phase Q F n y| < 1 / 4 := by
  have he : 1 / (2 ^ (n + 6) : ℝ) < 1 / 4 := by
    refine lt_of_le_of_lt (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2 ^ 6)
      (pow_le_pow_right₀ (by norm_num) (by omega : 6 ≤ n + 6))) (by norm_num)
  apply lt_of_le_of_lt _ he
  rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
  constructor
  · apply ciSup_le
    intro d
    linarith [(abs_le.mp (iter_close h d n hxy)).2, iter_le_phase h d n y]
  · apply ciSup_le
    intro d
    linarith [(abs_le.mp (iter_close h d n hxy)).1, iter_le_phase h d n x]

/-- An increment below one over a unit interval forces a strict increment
at one of the two adjacent slots. The last endpoint needs no extra slot. -/
theorem good_slot (h : PhaseData Q K R F) (n : ℕ) (x : X) (hu : 1 ≤ u)
    (hq : u ≤ Q n) (hd : extend (Q n) (F n x) u - extend (Q n) (F n x) (u - 1) < 1) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ Q n ∧ ⌊u⌋₊ ≤ s ∧ s ≤ ⌊u⌋₊ + 1 ∧
      F n x s - F n x (s - 1) < 1 := by
  let j := ⌊u⌋₊
  have hj : 1 ≤ j := Nat.le_floor (by simpa using hu)
  have hjq : j ≤ Q n := Nat.floor_le_of_le hq
  by_cases hg : F n x j - F n x (j - 1) < 1
  · exact ⟨j, hj, hjq, le_rfl, Nat.le_succ _, hg⟩
  have hju : (j : ℝ) ≤ u := Nat.floor_le (by linarith)
  have hprev : ((j - 1 : ℕ) : ℝ) ≤ u - 1 := by
    rw [Nat.cast_sub hj, Nat.cast_one]
    linarith
  have hleft := extend_diff (Q n) (F n x) hprev
  rw [extend_nat h n x (by omega : j - 1 ≤ Q n), Nat.cast_sub hj, Nat.cast_one] at hleft
  have hright : extend (Q n) (F n x) u < F n x j + (u - (j : ℝ)) := by linarith
  have hjlt : j < Q n := by
    by_contra! hge
    have heq : u = (j : ℝ) := le_antisymm (hq.trans (Nat.cast_le.mpr hge)) hju
    rw [heq, extend_nat h n x hjq] at hright
    linarith
  refine ⟨j + 1, by omega, hjlt, Nat.le_succ _, le_rfl, ?_⟩
  have hnext := cone_le (F n x) u (show j + 1 ≤ Q n from hjlt)
  have huj : u < (j : ℝ) + 1 := Nat.lt_floor_add_one u
  rw [Nat.cast_succ, max_eq_left (by linarith : 0 ≤ (j : ℝ) + 1 - u)] at hnext
  rw [Nat.add_sub_cancel]
  linarith

def shift (b : Bool) : ℝ := if b then 1 / 2 else 0

/-- A single shift works throughout the open quarter-neighborhood. -/
theorem stable_floor (hu : 1 ≤ u) :
    ∃ b : Bool, ∃ l : ℕ, ⌊u⌋₊ ≤ l ∧ l ≤ ⌊u⌋₊ + 1 ∧
      ∀ v : ℝ, |u - v| < 1 / 4 → ⌊v + shift b⌋₊ = l := by
  let j := ⌊u⌋₊
  have hlo : (j : ℝ) ≤ u := Nat.floor_le (by linarith)
  have hhi : u < (j : ℝ) + 1 := Nat.lt_floor_add_one u
  suffices ∃ b : Bool, ∃ l : ℕ, j ≤ l ∧ l ≤ j + 1 ∧
      (l : ℝ) + 1 / 4 ≤ u + shift b ∧ u + shift b ≤ (l : ℝ) + 3 / 4 by
    obtain ⟨b, l, hl, hl', ha, hb⟩ := this
    refine ⟨b, l, hl, hl', ?_⟩
    intro v hv
    rw [abs_lt] at hv
    have hv₀ : 0 ≤ v + shift b := by linarith [Nat.cast_nonneg (α := ℝ) l]
    exact (Nat.floor_eq_iff hv₀).mpr ⟨by linarith, by linarith⟩
  by_cases h₁ : u < (j : ℝ) + 1 / 4
  · refine ⟨true, j, le_rfl, Nat.le_succ _, ?_⟩
    simp only [shift, if_true]
    constructor <;> linarith
  by_cases h₂ : (j : ℝ) + 3 / 4 < u
  · refine ⟨true, j + 1, Nat.le_succ _, le_rfl, ?_⟩
    simp only [shift, if_true, Nat.cast_succ]
    constructor <;> linarith
  · refine ⟨false, j, le_rfl, Nat.le_succ _, ?_⟩
    simpa [shift] using And.intro (le_of_not_gt h₁) (le_of_not_gt h₂)

/-- Apply the offset before clipping to the nonempty row. -/
def slot (q : ℕ) (c : PhaseIndex) (u : ℝ) : ℕ :=
  min q (max 1 (⌊u + shift c.1⌋₊ + c.2.val - 1))

theorem stable_slot (hu : 1 ≤ u) {s : ℕ} (hs : 1 ≤ s) (hsq : s ≤ q)
    (hlo : ⌊u⌋₊ ≤ s) (hhi : s ≤ ⌊u⌋₊ + 1) :
    ∃ c : PhaseIndex, ∀ v : ℝ, |u - v| < 1 / 4 → slot q c v = s := by
  obtain ⟨b, l, hl, hl', hround⟩ := stable_floor hu
  refine ⟨(b, ⟨s + 1 - l, by omega⟩), ?_⟩
  intro v hv
  dsimp only [slot]
  rw [hround v hv]
  omega

end Phase

open Phase in
/-- Six fixed Borel candidates give recurrent synchronized strict slots. -/
theorem PhaseData.slots {Q K : ℕ → ℕ} {R : ℕ → X → X → Prop}
    {F : ℕ → X → ℕ → ℝ} (h : PhaseData Q K R F) : PhaseSlots Q R F := by
  refine ⟨fun n c x => slot (Q n) c (phase Q F n x), ?_, ?_, ?_⟩
  · intro n c
    exact (measurable_of_countable fun z : ℕ => min (Q n) (max 1 (z + c.2.val - 1))).comp
      ((measurable_phase h n).add measurable_const).nat_floor
  · intro n c x
    exact ⟨le_min (h.pos n) (le_max_left _ _), min_le_left _ _⟩
  · intro x m
    obtain ⟨n, hn, hd⟩ := recurrent h x m
    obtain ⟨hu, hq⟩ := phase_bounds h n x
    obtain ⟨s, hs, hsq, hlo, hhi, hg⟩ := good_slot h n x hu hq hd
    obtain ⟨c, hc⟩ := stable_slot hu hs hsq hlo hhi
    refine ⟨n, hn, c, ?_⟩
    dsimp only
    rw [hc (phase Q F n x) (by norm_num)]
    exact ⟨hg, fun y hxy => hc _ (phase_close h n hxy)⟩

end Weiss
