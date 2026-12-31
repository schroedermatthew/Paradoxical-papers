import LampQueries.Output
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # §2. A character uniformly separated from one for every modulus -/
open scoped Classical Real
noncomputable section
namespace LampQueries

variable {m : ℕ}

def angle (m : ℕ) := 2*π*(↑(m/2:ℕ):ℝ)/m
def root (m : ℕ) := Complex.exp (angle m * Complex.I)

theorem root_norm (m : ℕ) : ‖root m‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem root_sep (hm : 2 ≤ m) : 1 ≤ ‖1-root m‖ := by
  have p : 0 < (m:ℝ) := by positivity
  have lo : (m:ℝ) ≤ 4*↑(m/2:ℕ) := by exact_mod_cast (show m ≤ 4*(m/2) by omega)
  have hi : 2*(↑(m/2:ℕ):ℝ) ≤ m := by exact_mod_cast (show 2*(m/2) ≤ m by omega)
  have l : π/2 ≤ angle m := by
    rw [angle,le_div_iff₀ p]
    linarith [mul_le_mul_of_nonneg_left lo Real.pi_pos.le]
  have h : angle m ≤ π + π/2 := by
    rw [angle,div_le_iff₀ p]
    linarith [mul_le_mul_of_nonneg_left hi Real.pi_pos.le,mul_pos Real.pi_pos p]
  apply le_trans _ (Complex.re_le_norm _)
  simp [root,Complex.exp_re]
  exact Real.cos_nonpos_of_pi_div_two_le_of_le l h

theorem root_pow (hm : 2 ≤ m) : root m ^ m = 1 := by
  have p : (m:ℂ) ≠ 0 := by positivity
  rw [root,← Complex.exp_natCast_mul]
  convert Complex.exp_nat_mul_two_pi_mul_I (m/2) using 2
  unfold angle
  push_cast
  field_simp

def phase (k : Fin m) := root m ^ k.val

theorem unit_phase (k : Fin m) : ‖phase k‖ = 1 := by
  rw [phase,norm_pow,root_norm,one_pow]

theorem increment (hm : 2 ≤ m) (k l : Fin m) (step : l.val = (k.val+1)%m) :
    phase l = root m * phase k := by
  unfold phase
  rw [step,← pow_succ']
  by_cases h : k.val+1 < m
  · rw [Nat.mod_eq_of_lt h]
  rw [show k.val+1 = m by omega,Nat.mod_self,pow_zero,root_pow hm]

end LampQueries
