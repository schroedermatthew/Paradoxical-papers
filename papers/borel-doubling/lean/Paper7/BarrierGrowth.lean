import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Positivity

/-! # Paper 7 §13.2. Logarithmic lengths and exponential rates -/

open Filter Topology

namespace Paper7.Growth

theorem polynomial {t c : ℝ} (ht : 1 < t) (hc : 0 < c) :
    ∀ᶠ r : ℕ in atTop, ((r:ℝ)+1)^2 < c*t^r := by
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt 2 ht).eventually_lt_const
    (show (0:ℝ) < c/4 by positivity), eventually_ge_atTop 1] with r h hr
  have ht' : 0 < t := by linarith
  have he := (div_lt_iff₀ (show 0 < t^r by positivity)).mp h
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hsq := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ r+1)
    (show (r:ℝ)+1 ≤ 2*r by linarith) 2
  linarith

theorem root_rate {a : ℕ → ℝ} {c C q : ℝ} (hq : 1 < q) (hc : 0 < c)
    (ha : ∀ r, 0 ≤ a r)
    (lo : ∀ᶠ r in atTop, c*q^r ≤ a r*((r:ℝ)+1)^2)
    (up : ∀ᶠ r in atTop, a r ≤ C*q^r) :
    Tendsto (fun r => a r ^ ((r:ℝ)⁻¹)) atTop (𝓝 q) := by
  have hq' : 0 < q := by linarith
  apply tendsto_order.2
  constructor
  · intro y hy
    obtain ⟨b,hb,hbq⟩ := exists_between (max_lt hy hq')
    have bb := (le_max_right y 0).trans_lt hb
    filter_upwards [polynomial (show 1 < q/b by rwa [one_lt_div bb]) hc,
      lo,eventually_gt_atTop 0] with r h hlo hr
    rw [div_pow,← mul_div_assoc,lt_div_iff₀ (pow_pos bb _)] at h
    have lt : b^r < a r :=
      lt_of_mul_lt_mul_right (by rw [mul_comm]; exact h.trans_le hlo)
        (by positivity : 0 ≤ ((r:ℝ)+1)^2)
    have s := Real.rpow_lt_rpow (by positivity) lt (show 0 < ((r:ℝ)⁻¹) by positivity)
    rw [Real.pow_rpow_inv_natCast bb.le hr.ne'] at s
    exact ((le_max_left _ _).trans_lt hb).trans s
  · intro b hb
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (show 1 < b/q by
      rwa [one_lt_div hq'])).eventually (eventually_gt_atTop C),up,
      eventually_gt_atTop 0] with r h hup hr
    change C < (b/q)^r at h
    rw [div_pow,lt_div_iff₀ (pow_pos hq' _)] at h
    have s := Real.rpow_lt_rpow (ha r) (hup.trans_lt h)
      (show 0 < ((r:ℝ)⁻¹) by positivity)
    rw [Real.pow_rpow_inv_natCast (hq'.trans hb).le hr.ne'] at s
    exact s

noncomputable def digits (q v : ℝ) := ⌈Real.logb q (1/v)⌉₊

theorem digits_bounds {q v : ℝ} (hq : 1 < q) (hv : 0 < v) (hv1 : v ≤ 1) :
    1 ≤ q^(digits q v)*v ∧ q^(digits q v)*v ≤ q := by
  have hq' : 0 < q := by linarith
  have hh : 0 < 1/v := by positivity
  have h := (Real.logb_le_iff_le_rpow hq hh).mp (Nat.le_ceil _)
  rw [Real.rpow_natCast, div_le_iff₀ hv] at h
  refine ⟨h,?_⟩
  have hl := Real.logb_nonneg hq (show 1 ≤ 1/v by rwa [one_le_div hv])
  have hu := Real.rpow_lt_rpow_of_exponent_lt hq (Nat.ceil_lt_add_one hl)
  rw [Real.rpow_natCast,Real.rpow_add hq',Real.rpow_logb hq' hq.ne' hh,Real.rpow_one,
    div_mul_eq_mul_div,one_mul,lt_div_iff₀ hv] at hu
  exact hu.le

theorem fits {q : ℝ} (hq : 1 < q) (K : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∀ v : ℝ, 1 / ((r:ℝ)+1)^2 ≤ v → digits q v + K+2 ≤ r := by
  have hq' : 0 < q := by linarith
  filter_upwards [polynomial hq (show 0 < 1 / q^(K+2) by positivity),
    eventually_ge_atTop (K+2)] with r h hr
  rw [div_mul_eq_mul_div,one_mul,div_eq_mul_inv,← pow_sub₀ _ (ne_of_gt hq') hr] at h
  intro v hv
  have hv' : 0 < v := lt_of_lt_of_le (by positivity) hv
  have b : digits q v ≤ r-(K+2) := by
    apply Nat.ceil_le.mpr
    rw [Real.logb_le_iff_le_rpow hq (by positivity),Real.rpow_natCast]
    rw [div_le_iff₀ hv',mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < q^(r-(K+2)))).mp
      ((one_div_le_one_div_of_le (by positivity) h.le).trans hv)
  omega

end Paper7.Growth
