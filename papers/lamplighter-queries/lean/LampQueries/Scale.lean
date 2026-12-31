import LampQueries.Risk

/-! # §5. Explicit constants for the logarithmic address count and radius -/
open Finset
open scoped Classical
noncomputable section
namespace LampQueries.Box

variable {N : ℕ} {δ : ℝ}

theorem depth_le (pos : 0 < N) : depth N ≤ 16*N^2 := by
  rw [depth,Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  have le : N ≤ 2^N := Nat.lt_two_pow_self.le
  have e : 16*N*(N^(N+1))^2 ≤ 2^4*2^N*((2^N)^(N+1))^2 := by
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ le)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left le _) _)
  apply e.trans
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith

theorem count_le (pos : 0 < N) : (inputs N (depth N)).card ≤ (2*N)^(N+5) := by
  apply (input_count _ _).trans
  rw [show N+5 = N+1+4 by omega,pow_add (2*N) (N+1) 4]
  apply Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
  have h : N^2 ≤ N^4 := Nat.pow_le_pow_right pos (by decide)
  rw [mul_pow]
  exact (depth_le pos).trans (Nat.mul_le_mul_left 16 h)

theorem cost_le (pos : 0 < N) {v : W} (m : v ∈ inputs N (depth N)) :
    wordLength v ≤ 48*N^2 := by
  apply (input_radius m).trans
  unfold J
  nlinarith [depth_le pos]

def side (δ : ℝ) := ⌈6/δ⌉₊

theorem side_pos (pos : 0 < δ) : 0 < side δ := Nat.ceil_pos.mpr (by positivity)

theorem side_le (pos : 0 < δ) (hi : δ ≤ 1) : (side δ:ℝ) ≤ 7/δ := by
  have a : (side δ:ℝ) < 6/δ+1 := Nat.ceil_lt_add_one (by positivity)
  rw [le_div_iff₀ pos]
  linarith [mul_lt_mul_of_pos_right a pos,div_mul_cancel₀ (6:ℝ) pos.ne']

theorem risk_le (pos : 0 < δ) : 9/(2*(side δ:ℝ)) ≤ δ := by
  have pn := side_pos pos
  have a : 6/δ ≤ (side δ:ℝ) := Nat.le_ceil _
  rw [div_le_iff₀ pos] at a
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem log_side (pos : 0 < δ) (hi : δ ≤ 1) :
    Real.log (2*(side δ:ℝ)) ≤ 4*Real.log (2/δ) := by
  have pn := side_pos pos
  have le : 2*(side δ:ℝ) ≤ (2/δ)^4 := by
    have h : 2 ≤ 2/δ := (le_div_iff₀ pos).mpr (by linarith)
    have a := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 3
    rw [pow_succ]
    have b := mul_le_mul_of_nonneg_right a (show (0:ℝ) ≤ 2/δ by positivity)
    refine le_trans ?_ b
    rw [← mul_div_assoc,le_div_iff₀ pos]
    have e := side_le pos hi
    rw [le_div_iff₀ pos] at e
    linarith
  have e := Real.log_le_log (by positivity) le
  rw [Real.log_pow] at e
  norm_num at e
  exact e

theorem log_count (pos : 0 < δ) (hi : δ ≤ 1) :
    Real.log (inputs (side δ) (depth (side δ))).card ≤ 48/δ * Real.log (2/δ) := by
  let N := side δ
  have pn := side_pos pos
  have pn' : 0 < N := pn
  have l : 0 ≤ Real.log (2/δ) :=
    Real.log_nonneg ((le_div_iff₀ pos).mpr (by linarith))
  have side' : (N:ℝ)+5 ≤ 12/δ := by
    have b : (N:ℝ) ≤ 7/δ := side_le pos hi
    rw [le_div_iff₀ pos] at b ⊢
    linarith
  by_cases e : (inputs N (depth N)).card = 0
  · unfold N at e
    rw [e,Nat.cast_zero,Real.log_zero]
    positivity
  have a : ((inputs N (depth N)).card:ℝ) ≤ (2*(N:ℝ))^(N+5) := by
    exact_mod_cast count_le pn'
  have b := Real.log_le_log (by positivity) a
  rw [Real.log_pow,Nat.cast_add,Nat.cast_ofNat] at b
  apply b.trans
  have c : 0 ≤ Real.log (2*(N:ℝ)) := Real.log_nonneg (by
    have : (1:ℝ) ≤ N := by exact_mod_cast pn'
    linarith)
  exact (mul_le_mul side' (log_side pos hi) c (by positivity)).trans_eq (by ring)

theorem radius_le (pos : 0 < δ) (hi : δ ≤ 1) {v : W}
    (m : v ∈ inputs (side δ) (depth (side δ))) :
    (wordLength v:ℝ) ≤ 2352/δ^2 := by
  have e : (wordLength v:ℝ) ≤ 48*(side δ:ℝ)^2 := by exact_mod_cast cost_le (side_pos pos) m
  apply e.trans
  have h := pow_le_pow_left₀ (by positivity) (side_le pos hi) 2
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 48)).trans_eq (by ring)

end LampQueries.Box
