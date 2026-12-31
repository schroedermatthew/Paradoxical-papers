import LampDimension.Descriptions
import LampDimension.Copies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # §4. Logarithmic bound on the number of independent copies -/

noncomputable section
open scoped Classical
namespace LampDimension.Routes


theorem log_base_bound {u a : ℝ} (hu : 1 ≤ u) (ha : 0 < a)
    (hi : a ≤ 2048 * u^2) :
    Real.log a ≤ 13 * Real.log (u+1) := by
  have b : 2 ≤ u + 1 := by linarith
  have p : 0 < u+1 := by linarith
  have g : 2048*u^2 ≤ (u+1)^13 := by
    rw [show (13:ℕ) = 11+2 by rfl,pow_add]
    have l : (2048:ℝ) ≤ (u+1)^11 := by
      have t := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) b 11
      norm_num at t
      exact t
    exact mul_le_mul l (pow_le_pow_left₀ (by linarith) (by linarith) _) (sq_nonneg _)
      (by positivity)
  have e := Real.log_le_log ha (hi.trans g)
  simpa only [Real.log_pow,Nat.cast_ofNat] using e

theorem outer_bounds (m R : ℕ) :
    0 < (desc m m R).card ∧
      (desc m m R).card ≤ (dim m + R)^(dim m + 1) := by
  rw [desc_card]
  refine ⟨Nat.mul_pos (by omega) (Nat.choose_pos (by omega)),?_⟩
  rw [pow_succ']
  exact Nat.mul_le_mul (by unfold dim; omega) (Nat.choose_le_pow _ _)

theorem log_size {m R : ℕ} {u : ℝ} (hu : 1 ≤ u) (hd : (dim m:ℝ) ≤ 74*u)
    (hi : ((dim m + R : ℕ):ℝ) ≤ 2048*u^2) :
    let H := (desc m m R).card
    Real.log (4*((H*H:ℕ):ℝ)) ≤ 2000*u*Real.log (u+1) := by
  intro H
  let a : ℝ := ((dim m + R : ℕ):ℝ)
  have pa : 0 < a := Nat.cast_pos.mpr (by unfold dim; omega)
  have big := log_base_bound hu pa hi
  have p : 0 < (H:ℝ) := Nat.cast_pos.mpr (outer_bounds m R).1
  have q : (H:ℝ) ≤ a^(dim m+1) := by
    unfold H a
    exact_mod_cast (outer_bounds m R).2
  have low := Real.log_le_log (show (0:ℝ) < 2 by norm_num)
    (show 2 ≤ u+1 by linarith)
  have non : 0 ≤ Real.log (u+1) := Real.log_nonneg (by linarith)
  have bound : Real.log H ≤ (75*u)*(13*Real.log (u+1)) := by
    have e := Real.log_le_log p q
    rw [Real.log_pow] at e
    refine e.trans (mul_le_mul_of_nonneg_left big (Nat.cast_nonneg _) |>.trans ?_)
    exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)
  rw [Nat.cast_mul,Real.log_mul (by norm_num) (by positivity),Real.log_mul p.ne' p.ne',
    show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
  push_cast
  linarith [mul_le_mul_of_nonneg_right hu non]

theorem copies_bound {m R : ℕ} {u ε : ℝ} (he : 0 < ε) (le : ε ≤ 1/2)
    (hu : 1 ≤ u) (hd : (dim m:ℝ) ≤ 74*u)
    (hi : ((dim m + R : ℕ):ℝ) ≤ 2048*u^2) :
    let H := (desc m m R).card
    (Copies.copies (H*H) (dim m) ε : ℝ) ≤ 1000000*ε⁻¹*u^2*Real.log (u+1) := by
  intro H
  let t := Real.log (u+1)
  let b := Real.log (4*((H*H:ℕ):ℝ))
  have b0 : 0 ≤ b := by
    apply Real.log_nonneg
    have d : (1 : ℝ) ≤ ((H*H:ℕ):ℝ) := by
      have h : 1 ≤ H*H := Nat.mul_pos (outer_bounds m R).1 (outer_bounds m R).1
      exact_mod_cast h
    linarith
  have t0 : 1/2 ≤ t := by
    have e := Real.log_le_log (show (0:ℝ)<2 by norm_num) (show 2 ≤ u+1 by linarith)
    unfold t
    linarith [Real.log_two_gt_d9]
  have major : 6*(dim m:ℝ)*b ≤ 888000*u^2*t := by
    have e : b ≤ 2000*u*t := log_size hu hd hi
    calc
      _ ≤ (6*(74*u))*(2000*u*t) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num)) e b0 (by linarith)
      _ = _ := by ring
  have one : ε ≤ u^2*t := le.trans (t0.trans (by
    have h : 1 ≤ u^2 := one_le_pow₀ hu
    simpa using mul_le_mul_of_nonneg_right h (show 0 ≤ t by linarith)))
  unfold Copies.copies
  rw [Nat.cast_add,Nat.cast_one]
  refine (add_le_add_left (Nat.floor_le (show 0 ≤ 6*(dim m:ℝ)*b/ε by positivity)) 1).trans ?_
  change 6*(dim m:ℝ)*b/ε + 1 ≤ 1000000*ε⁻¹*u^2*t
  rw [show 1000000*ε⁻¹*u^2*t = (1000000*u^2*t)/ε by ring]
  apply le_of_mul_le_mul_right _ he
  rw [add_mul,div_mul_cancel₀ _ he.ne',one_mul,div_mul_cancel₀ _ he.ne']
  linarith

end LampDimension.Routes
