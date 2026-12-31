import PadicSeparation.Cylinders
import PadicSeparation.Centers

/-! §4.1. Precision rounded upward and the cost at a fixed degree. -/
noncomputable section
open MeasureTheory Metric
open scoped ENNReal
namespace PadicSeparation
variable {p : ℕ} [hp : Fact p.Prime]

def depth (p : ℕ) (τ : ℝ) (k n : ℕ) :=
  ⌈τ * evenAbove n * Real.logb p ((2:ℝ)^k)⌉₊

def disk (τ : ℝ) (k n : ℕ) (x : ℤ_[p]) := cylinder (depth p τ k n) x

theorem radius_le (τ : ℝ) (k n : ℕ) :
    ((p:ℝ)^(depth p τ k n))⁻¹ ≤ (((2:ℝ)^k)^(-τ))^evenAbove n := by
  have pp : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have h := Real.rpow_le_rpow_of_exponent_le pp.le
    (Nat.le_ceil (τ * evenAbove n * Real.logb p ((2:ℝ)^k)))
  rw [Real.rpow_natCast,mul_comm _ (Real.logb _ _),Real.rpow_mul (by positivity),
    Real.rpow_logb (by positivity) pp.ne' (by positivity),
    Real.rpow_mul_natCast (by positivity)] at h
  rw [Real.rpow_neg (by positivity),inv_pow]
  rw [mul_comm (Real.logb _ _)] at h
  exact inv_anti₀ (by positivity) h

theorem disk_bound {τ s : ℝ} (hs : 0 ≤ s) (k n : ℕ) (x : ℤ_[p]) :
    ediam (disk τ k n x) ^ s ≤ ENNReal.ofReal ((((2:ℝ)^k)^(-τ*s))^evenAbove n) := by
  have le := (cyl_diam (depth p τ k n) x).trans (ENNReal.ofReal_le_ofReal (radius_le τ k n))
  have b := ENNReal.rpow_le_rpow le hs
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hs,
    ← Real.rpow_natCast_mul (by positivity),mul_comm (evenAbove n : ℝ),
    Real.rpow_mul_natCast (by positivity), ← Real.rpow_mul (by positivity)] at b
  exact b

theorem by_degree {a C τ s : ℝ} (h : FactorCount a C) {k n : ℕ} (hn : n ≤ 2^k)
    (f : Set ℤ_[p] → ℝ≥0∞)
    (bd : ∀ x : ℤ_[p], f (disk τ k n x) ≤ ENNReal.ofReal ((((2:ℝ)^k)^(-τ*s))^evenAbove n)) :
    ∑' i : centers p a (2^k) n, f (disk τ k n i.val) ≤
      ENNReal.ofReal ((n:ℝ) * (C*((2:ℝ)^k)^(a+1-τ*s))^evenAbove n) := by
  let w := (((2:ℝ)^k)^(-τ*s))^evenAbove n
  have le := centers_card p h hn
  rw [Nat.cast_pow,Nat.cast_ofNat] at le
  have t := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right le (by unfold w; positivity : 0 ≤ w))
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,mul_assoc _ _ w,
    ← mul_pow, mul_assoc C,← Real.rpow_add (by positivity), neg_mul,← sub_eq_add_neg] at t
  refine le_trans ?_ t
  rw [tsum_fintype]
  simpa only [Finset.sum_const, Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) =>
      bd (i : centers p a (2^k) n).val))

end PadicSeparation
