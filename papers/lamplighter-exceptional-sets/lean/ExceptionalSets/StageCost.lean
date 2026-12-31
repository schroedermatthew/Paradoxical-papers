import ExceptionalSets.Budget

/-! §4.2. The first scale reaching n has cost exponential in the square root of n+1. -/
noncomputable section
namespace ExceptionalSets
variable {p c n i : ℕ}

theorem stage_top (hc : 1 ≤ c) (n : ℕ) : n ≤ stage c n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [stage]
    have pos : 0 < 2^n*(c*2^n) := by positivity
    omega

theorem choose_stage (hc : 1 ≤ c) (le : n ≤ stage c i) :
    ∃ j ≤ i, n ≤ stage c j ∧ (2:ℝ)^j ≤ 4*Real.sqrt ((n:ℝ)+1) := by
  have ex := show ∃ j, n ≤ stage c j from ⟨i,le⟩
  refine ⟨Nat.find ex,Nat.find_min' ex le,Nat.find_spec ex,?_⟩
  have one : (1:ℝ) ≤ Real.sqrt (n+1) := Real.one_le_sqrt.mpr (by simp)
  generalize he : Nat.find ex = j
  match j with
  | 0 => norm_num; linarith
  | 1 => norm_num; linarith
  | l+2 =>
    have low : stage c (l+1) < n :=
      lt_of_not_ge (Nat.find_min ex (show l+1 < Nat.find ex by omega))
    have t : (2^l)^2 ≤ n := by
      rw [stage] at low
      rw [sq]
      exact le_trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hc)) (by omega)
    have r : (2:ℝ)^l ≤ Real.sqrt ((n:ℝ)+1) :=
      Real.le_sqrt_of_sq_le (by linarith [show ((2:ℝ)^l)^2 ≤ n by exact_mod_cast t])
    rw [pow_add]
    linarith

def gaugeConst (p c : ℕ) := Real.log 4 + 28*c*Real.log p

theorem gaugeConst_pos (hp : 2 ≤ p) (c : ℕ) : 0 < gaugeConst p c := by
  have a : 1 < (p:ℝ) := by exact_mod_cast hp
  unfold gaugeConst
  exact add_pos_of_pos_of_nonneg (Real.log_pos (by norm_num))
    (mul_nonneg (by positivity) (Real.log_nonneg a.le))

theorem budget_estimate (hp : 2 ≤ p)
    (h : (2:ℝ)^i ≤ 4*Real.sqrt ((n:ℝ)+1)) :
    2*(budget p c i:ℝ) ≤ Real.exp (gaugeConst p c * Real.sqrt ((n:ℝ)+1)) := by
  have a : 1 < (p:ℝ) := by exact_mod_cast hp
  have one : (1:ℝ) ≤ Real.sqrt (n+1) := Real.one_le_sqrt.mpr (by simp)
  rw [budget,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,
    show (2:ℝ)*2=4 by norm_num,← Real.log_le_iff_le_exp (by positivity),
    Real.log_mul (by norm_num) (by positivity),Real.log_pow,gaugeConst]
  push_cast
  linarith [mul_le_mul_of_nonneg_left h
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) c) (Real.log_nonneg a.le)),
    mul_le_mul_of_nonneg_left one (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4))]

/-- The paper's closed form, in exact natural-number arithmetic. -/
theorem stage_formula (c i : ℕ) : stage c i = c*(4^i-1)/3 := by
  have e (j : ℕ) : 3*stage c j + c = c*4^j := by
    induction j with
    | zero => simp [stage]
    | succ j ih =>
      have a : 2^j * 2^j = (4:ℕ)^j := by rw [← mul_pow]; rfl
      rw [stage,pow_succ]
      calc
        _ = (3 * stage c j + c) + 3*c*(2^j * 2^j) := by ring
        _ = _ := by rw [ih,a]; ring
  rw [Nat.mul_sub,← e,mul_one,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]

theorem stage_strict (hc : 1 ≤ c) : StrictMono (stage c) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [stage]
  exact Nat.lt_add_of_pos_right (by positivity)

/-- Growth at every level, independently of a cover or choice of terminal scale. -/
theorem layer_budget (hp : 2 ≤ p) (hc : 1 ≤ c) (i : ℕ) :
    (budget p c i:ℝ) ≤ Real.exp (gaugeConst p c * Real.sqrt ((stage c i:ℝ)+1)) := by
  obtain ⟨j,ji,h,cost⟩ := choose_stage hc (le_refl (stage c i))
  have eq := le_antisymm ji ((stage_strict hc).le_iff_le.mp h)
  subst j
  exact le_trans (by linarith [Nat.cast_nonneg (α := ℝ) (budget p c i)])
    (budget_estimate hp cost)

end ExceptionalSets
