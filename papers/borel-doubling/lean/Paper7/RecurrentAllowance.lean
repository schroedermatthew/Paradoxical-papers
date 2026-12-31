import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Paper7.RecurrentLevels

/-! # Paper 7 §§5.3 and 7.2. The exact dyadic allowances

The positive levels start at one. The integral estimates use their
reciprocal denominators, and only need finitely many terms at a time.
-/

namespace Paper7.Recurrent

/-- The cost allowed at positive level `j`, as a multiple of the available budget. -/
noncomputable def allowance (n j : ℕ) : ℝ := (1/2:ℝ)^j / (4*n)

/-- The unspent fraction after the first m positive levels is precisely 2⁻ᵐ. -/
theorem allowance_partial (n m : ℕ) :
    ∑ i ∈ Finset.range m, allowance n (i+1) = (1-(1/2:ℝ)^m) / (4*n) := by
  simp only [allowance, div_eq_mul_inv, ← Finset.sum_mul]
  congr 1
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-- The total allowance is 1/(4n). -/
theorem allowance_sum (n : ℕ) : HasSum (fun i => allowance n (i+1)) (1 / (4*n)) := by
  have h := hasSum_geometric_two.mul_right (1/2)
  rw [show (2:ℝ) * (1/2) = 1 by norm_num] at h
  simpa only [allowance, pow_succ] using h.div_const (4*n)

/-- Clearing denominators in the strict inequality for the number of pairs. -/
theorem allowance_strict {n j : ℕ} (hn : 2 ≤ n) (hj : 0 < j) :
    ((plan n j).width - 2 : ℝ) * allowance n j > T n j := by
  have hp : (0:ℝ) < 4*n := by positivity
  rw [allowance, one_div, inv_pow, ← mul_div_assoc, gt_iff_lt, lt_div_iff₀ hp,
    ← div_eq_mul_inv, lt_div_iff₀ (by positivity)]
  have h : (4:ℝ)*n*2^j*T n j < ((plan n j).width:ℝ)-2 := by
    rw [(target_formula hj).2, denominator]
    push_cast
    linarith
  linarith only [h]

end Paper7.Recurrent
