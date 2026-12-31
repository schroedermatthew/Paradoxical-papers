import LampDimension.Geometric
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # §§4.2 and 4.4. Independent copies and the stated strict local-lemma test -/
open Finset
open scoped Classical
noncomputable section
namespace LampDimension.Copies

variable {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (bad : Ω → Prop) {ε : ℝ}

def count {M : ℕ} (x : Fin M → Ω) := ∑ i, if bad (x i) then (1:ℝ) else 0

theorem product (f : Ω → ℝ) (M : ℕ) :
    ∑ x : Fin M → Ω, ∏ i, f (x i) = (∑ u, f u)^M := by
  simpa using sum_prod_piFinset univ (fun _i : Fin M => f)

theorem moment (total : ∑ u, p u = 1) (M : ℕ) :
    ∑ x : Fin M → Ω, (∏ i, p (x i)) * Real.exp (Real.log 2 * count bad x) =
      (1 + ∑ u, if bad u then p u else 0)^M := by
  let f := fun u => p u + if bad u then p u else 0
  have e (u : Ω) : p u * Real.exp (Real.log 2 * if bad u then 1 else 0) = f u := by
    by_cases h : bad u <;> simp [h,f,Real.exp_log,show (0:ℝ)<2 by norm_num]
    ring
  calc
    _ = ∑ x : Fin M → Ω, ∏ i, f (x i) := by
      refine sum_congr rfl fun x _ => ?_
      rw [count,Finset.mul_sum,Real.exp_sum,← prod_mul_distrib]
      exact prod_congr rfl fun i _ => e _
    _ = _ := by rw [product]; unfold f; rw [sum_add_distrib,total]

theorem concentration (nonneg : ∀ u, 0 ≤ p u) (total : ∑ u, p u = 1)
    (rare : ∑ u, (if bad u then p u else 0) ≤ ε/2) (M : ℕ) :
    ∑ x : Fin M → Ω, (if ε*M < count bad x then ∏ i, p (x i) else 0) ≤
      Real.exp (-(ε*M)/6) := by
  have b : 0 ≤ ∑ u, if bad u then p u else 0 :=
    sum_nonneg fun i _ => by split; exacts [nonneg i,le_rfl]
  have en : 0 ≤ ε := by linarith
  apply le_of_mul_le_mul_left _ (Real.exp_pos (Real.log 2 * (ε*M)))
  rw [Finset.mul_sum,← Real.exp_add]
  apply le_trans (b := ∑ x : Fin M → Ω, (∏ i, p (x i)) *
    Real.exp (Real.log 2 * count bad x))
  · refine sum_le_sum fun x _ => ?_
    have pos := prod_nonneg (s := univ) (f := fun i => p (x i)) fun i _ => nonneg _
    split
    · rename_i h
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le
        (by linarith [Real.log_two_gt_d9]))) pos
    rw [mul_zero]
    exact mul_nonneg pos (Real.exp_pos _).le
  rw [moment p bad total]
  have e : 1+(∑ u, if bad u then p u else 0) ≤ Real.exp (ε/2) := by
    linarith [Real.add_one_le_exp (ε/2)]
  refine (pow_le_pow_left₀ (by linarith) e M).trans ?_
  rw [← Real.exp_natCast_mul,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right
    (show (2:ℝ)/3 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    (show 0 ≤ ε*M by positivity)]

def copies (N K : ℕ) (ε : ℝ) := ⌊6*K*Real.log (4*N)/ε⌋₊+1

theorem strict (pos : 0 < ε) {N : ℕ} (pn : 0 < N) (K : ℕ) :
    Real.exp (-(ε*copies N K ε)/6) * (4*(N:ℝ))^K < 1 := by
  have e : 6*K*Real.log (4*N)/ε < copies N K ε := by
    rw [copies,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  rw [div_lt_iff₀ pos] at e
  have eq : (4*(N:ℝ))^K = Real.exp (K*Real.log (4*N)) := by
    rw [Real.exp_natCast_mul,Real.exp_log (by positivity)]
  rw [eq,← Real.exp_add,Real.exp_lt_one_iff]
  linarith

end LampDimension.Copies
