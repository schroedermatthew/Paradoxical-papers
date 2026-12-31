import PadicSeparation.Exceptional
import PadicSeparation.Polynomials

/-! # §5. Growth of the maxima, including the degree 2N and height N¹² application -/
noncomputable section
open Filter Polynomial
open scoped ENNReal
namespace PadicSeparation

/-- An eventual bound by C n log n. This rules out infinite maxima
at large scales even when the sequence is extended-natural-valued. -/
def NLog (f : ℕ → ℕ∞) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    (f n).toENNReal ≤ ENNReal.ofReal (C * n * Real.log n)

namespace NLog

theorem mono {f g : ℕ → ℕ∞} (hf : NLog f) (le : ∀ n, g n ≤ f n) : NLog g := by
  obtain ⟨C,pos,cost⟩ := hf
  exact ⟨C,pos,cost.mono fun n h => (ENat.toENNReal_mono (le n)).trans h⟩

theorem double {f : ℕ → ℕ∞} (hf : NLog f) : NLog fun n => f (2*n) := by
  obtain ⟨C,pos,cost⟩ := hf
  obtain ⟨k,hk⟩ := eventually_atTop.1 cost
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop 2] with n high lo
  refine (hk (2*n) (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
  push_cast
  have e : (2:ℝ) ≤ n := by exact_mod_cast lo
  have d := Real.log_le_log (by norm_num) e
  rw [Real.log_mul (by norm_num) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left d (show 0 ≤ C * n by positivity)]

end NLog

variable {p : ℕ} [hp : Fact p.Prime] {x : ℤ_[p]}

theorem growth_of_finite {a : ℝ} (fin : L a x ≠ ∞) : NLog (fun n => V a n x) := by
  have pp : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  obtain ⟨B,_,a1,_⟩ := ENNReal.lt_iff_exists_real_btwn.mp (lt_top_iff_ne_top.mpr fin)
  have bp := ENNReal.ofReal_pos.mp (zero_le.trans_lt a1)
  refine ⟨B / Real.log p,div_pos bp (Real.log_pos pp),?_⟩
  unfold L at a1
  filter_upwards [eventually_lt_of_limsup_lt a1,eventually_ge_atTop 2] with n b big
  have np : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n from big)
  have s : 0 < (n:ℝ) * Real.logb p n := mul_pos (by positivity) (Real.logb_pos pp np)
  have t := (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr s).ne' ENNReal.ofReal_ne_top).mp
    (show (V a n x).toENNReal / ENNReal.ofReal (n * Real.logb p n) ≤ ENNReal.ofReal B from b.le)
  rw [← ENNReal.ofReal_mul bp.le] at t
  refine t.trans_eq (congrArg ENNReal.ofReal ?_)
  unfold Real.logb
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← mul_div_assoc,← mul_div_assoc,mul_assoc]

theorem twelve_le (n : ℕ) : maxVal (2*n) (n^12) x ≤ V 12 (2*n) x := by
  have small : n^12 ≤ ⌊((2*n:ℕ):ℝ)^(12:ℝ)⌋₊ := by
    rw [show (12:ℝ) = (↑(12:ℕ):ℝ) by norm_num,Real.rpow_natCast,← Nat.cast_pow,
      Nat.floor_natCast]
    exact Nat.pow_le_pow_left (by omega) _
  apply maxVal_le
  intro c ne h
  apply le_maxVal ne
  intro i
  exact ⟨(neg_le_neg (Int.ofNat_le.mpr small)).trans (h i).1,
    (h i).2.trans (Int.ofNat_le.mpr small)⟩

/-- The maximum in [A, §1] uses degree 2N but only height N¹². -/
theorem twelve_growth (fin : L 12 x ≠ ∞) : NLog fun n => maxVal (2*n) (n^12) x :=
  (growth_of_finite fin).double.mono twelve_le

theorem twelve_polynomials (fin : L 12 x ≠ ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ F : ℤ[X], allowed (2*n) (n^12) F →
      (ν (F.aeval x)).toENNReal ≤ ENNReal.ofReal (C*n*Real.log n) := by
  obtain ⟨C,pos,cost⟩ := twelve_growth fin
  refine ⟨C,pos,?_⟩
  filter_upwards [cost] with n h
  intro F ad
  apply le_trans _ h
  apply ENat.toENNReal_mono
  rw [maxVal_eq]
  exact le_iSup_of_le ⟨F,ad⟩ le_rfl

end PadicSeparation
