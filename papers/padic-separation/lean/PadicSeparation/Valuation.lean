import PadicSeparation.Cover

/-! §3 and §4.2. Convert the squared Hensel estimate to an additive
valuation inequality, including exact roots and the equality case. -/
noncomputable section
open Polynomial Filter
namespace PadicSeparation
variable {p : ℕ} [hp : Fact p.Prime]

theorem log_norm {x : ℤ_[p]} (h : x ≠ 0) :
    Real.logb p ‖x‖ = -(x.valuation:ℝ) := by
  have pp : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  rw [PadicInt.norm_eq_zpow_neg_valuation h,zpow_neg,zpow_natCast,Real.logb_inv,
    Real.logb_pow,show Real.logb p p = 1 from div_self (Real.log_pos pp).ne',mul_one]

theorem root_outside {F : ℤ[X]} {x Δ G : ℤ_[p]} (ne : Δ ≠ 0)
    (h : F.aeval x ∣ Δ - (F.derivative.aeval x)^2 * G)
    {b : ℝ} (half : (Δ.valuation:ℝ) ≤ 2*b)
    (out : ∀ y : ℤ_[p], aeval y F = 0 → ¬ (⌈b⌉₊:ℕ∞) ≤ ν (x-y)) :
    aeval x F ≠ 0 ∧ ((aeval x F).valuation:ℝ) ≤ b + Δ.valuation/2 := by
  have nz : aeval x F ≠ 0 := fun z => out x z (by simp [ν])
  have pp : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  refine ⟨nz,?_⟩
  rcases lt_or_ge ‖aeval x F‖ ‖Δ‖ with s|s
  · obtain ⟨y,r,l⟩ := lemma3_of_congruence F x Δ G h s
    have o := out y r
    have diff : x-y ≠ 0 := fun e => o (by simp [e,ν])
    rw [ν,ite_eq_right diff,ENat.natCast_le_natCast,not_le,Nat.lt_ceil] at o
    have t := Real.logb_le_logb_of_le pp
      (mul_pos (pow_pos (norm_pos_iff.mpr diff) _) (norm_pos_iff.mpr ne)) l
    rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow,Real.logb_pow,
      log_norm diff, log_norm ne, log_norm nz,Nat.cast_ofNat] at t
    linarith
  have t := Real.logb_le_logb_of_le pp (norm_pos_iff.mpr ne) s
  rw [log_norm ne,log_norm nz] at t
  linarith

theorem constant_valuation (z : ℤ) (hz : z ≠ 0) :
    ((z : ℤ_[p]).valuation:ℝ) ≤ Real.logb p (M (C z)) := by
  have pp : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  let d := (z : ℤ_[p]).valuation
  have v : PadicInt.toZModPow d (z:ℤ_[p]) = 0 := (digits _ _).mp (by
    simp [ν,hz,d])
  rw [map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd] at v
  have dv : ((p^d:ℕ) : ℤ) ∣ |z| := by
    rcases le_total 0 z with u|u
    · rwa [abs_of_nonneg u]
    · rwa [abs_of_nonpos u,dvd_neg]
  have abs := Int.le_of_dvd (abs_pos.mpr hz) dv
  have le : (p:ℝ)^d ≤ |(z:ℝ)| := by exact_mod_cast abs
  rw [Real.le_logb_iff_rpow_le pp (show 0 < M (C z) from zero_lt_one.trans_le
    (M_ge (C_ne_zero.mpr hz))),Real.rpow_natCast]
  rw [M,Polynomial.map_C,mahlerMeasure_eq_leadingCoeff_mul_prod_roots,roots_C,leadingCoeff_C]
  simpa [Complex.norm_intCast] using le

end PadicSeparation
