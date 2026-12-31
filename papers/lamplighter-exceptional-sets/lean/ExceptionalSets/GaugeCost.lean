import ExceptionalSets.CountableGauge
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # §4.3. Gauge costs are eventually bounded by the q-power of the radius -/

noncomputable section
open Set Filter Topology
open scoped Classical ENNReal NNReal
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime] {S U : Set ℤ_[p]}

def radius (p n : ℕ) := (p:ℝ)^(-(n:ℤ))

theorem radius_pos (n : ℕ) : 0 < radius p n := by
  have v : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  unfold radius
  positivity

theorem radius_zero (p : ℕ) [hp : Fact p.Prime] :
    Tendsto (radius p) atTop (𝓝 0) := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ (p:ℝ)⁻¹) (inv_lt_one_of_one_lt₀ h)
  change Tendsto (fun n => radius p n) atTop (𝓝 0)
  simpa [radius,zpow_neg,inv_pow] using t

theorem sqrt_compare {C d : ℝ} (a : 0 < C) (b : 0 < d) :
    ∀ᶠ n : ℕ in atTop, C * Real.sqrt ((n:ℝ)+1) ≤ n*d := by
  obtain ⟨N,h⟩ := exists_nat_gt (2*C^2/d^2)
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  have l : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have u : (N:ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have e := (div_lt_iff₀ (by positivity : 0 < d^2)).mp (h.trans_le u)
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ C^2*(n+n) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ = (2*C^2)*n := by ring
    _ ≤ (n*d^2)*n := mul_le_mul_of_nonneg_right e.le (by positivity)
    _ = _ := by ring

theorem gauge_le_power (p : ℕ) [hp : Fact p.Prime] {C q : ℝ} (hc : 0 < C) (lt : q < 1) :
    ∀ᶠ n : ℕ in atTop, ballCost p C n ≤ (radius p n)^q := by
  have gt : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  have pos := Real.log_pos gt
  filter_upwards [sqrt_compare hc (mul_pos (sub_pos.mpr lt) pos)] with n h
  rw [← Real.log_le_log_iff (ballCost_pos _ _) (Real.rpow_pos_of_pos (radius_pos _) _)]
  change Real.log (radius p n * Real.exp (C * Real.sqrt ((n:ℝ)+1))) ≤ Real.log (radius p n ^ q)
  rw [Real.log_mul (radius_pos (p := p) n).ne' (Real.exp_pos _).ne',Real.log_exp,
    Real.log_rpow (radius_pos _),radius,Real.log_zpow,Int.cast_neg,Int.cast_natCast]
  linarith

theorem cost_tends_zero (p : ℕ) [hp : Fact p.Prime] {C : ℝ} (hc : 0 < C) :
    Tendsto (fun n => ballCost p C n) atTop (𝓝 0) := by
  have h := (radius_zero p).rpow_const (p := (1/2:ℝ)) (.inr (by norm_num))
  rw [Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0)] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun n => (ballCost_pos _ _).le) (gauge_le_power p hc (by norm_num))

end ExceptionalSets
