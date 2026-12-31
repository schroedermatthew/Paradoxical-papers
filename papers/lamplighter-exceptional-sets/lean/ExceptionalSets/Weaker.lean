import ExceptionalSets.Box

/-! §1. The older local bound holds with every positive coefficient. -/
open Set Filter Topology
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime] {S : Set ℤ_[p]}

theorem LocalBound.sqrt_estimate (h : LocalBound S) {C : ℝ} (pos : 0 < C) :
    ∀ᶠ n : ℕ in atTop, (p:ℝ) ^ ((n:ℝ)-C*Real.sqrt n) ≤ count n S := by
  obtain ⟨c,hc,b⟩ := h
  have pp : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have top : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have a := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp top).div_const (Real.log p)
  have u : Tendsto (fun n : ℕ => Real.logb p (Real.sqrt n) / Real.sqrt n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.logb,div_right_comm,id_eq,zero_div] using a
  have t : Tendsto (fun n : ℕ => Real.logb p c / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop top
  have l := (u.const_mul 2).sub t
  rw [mul_zero,sub_zero] at l
  filter_upwards [b,l.eventually_lt_const pos,eventually_gt_atTop 0] with n bn small hn
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have sp := Real.sqrt_pos.mpr np
  rw [← mul_div_assoc,← sub_div,div_lt_iff₀ sp] at small
  have id : Real.logb p p = 1 := div_self (Real.log_pos pp).ne'
  have eq : Real.logb p n = 2 * Real.logb p (Real.sqrt n) := by
    simpa only [Real.sq_sqrt np.le, Nat.cast_ofNat] using
      (Real.logb_pow (p:ℝ) (Real.sqrt n) 2)
  apply le_trans _ bn
  rw [← Real.le_logb_iff_rpow_le pp (by positivity), Real.logb_div (by positivity) np.ne',
    Real.logb_mul hc.ne' (by positivity),Real.logb_pow,id,mul_one,eq]
  linarith

end ExceptionalSets
