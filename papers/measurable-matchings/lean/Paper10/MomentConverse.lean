import Paper10.Moment
import Paper10.PropSeven

/-!
# Paper 10: the third moment is the limit of the summation argument (Section 10.1)

If the sum of the numbers `2⁻ᴶ P_J R_J` is finite, then the third moment of `f` is finite. The reason is that `P_J R_J ≥ D_J³`, and that
`f*` is at most `D_{j+1}` on the interval from `2⁻⁽ʲ⁺¹⁾` to `2⁻ʲ`. So the sum of the bounds for the path lengths converges exactly for a
finite third moment (`sum_cost_iff`). The last part is the remark of Section 7.2 that the single upper bound `2^(j/3) ‖f‖₃` for each `D_j`
would not be enough (`avgE_le_crude`, `sum_crude`).
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℕ}

/-- The function `f*` decreases. -/
theorem fstar_anti [IsFiniteMeasure μ] (hf : Measurable f) {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) : fstar μ f r ≤ fstar μ f s := by
  rw [fstar_eq hf hs, fstar_eq hf (hs.trans_le hsr)]
  refine tsum_le_tsum fun a => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (hsr.trans h1) h2
  · exact zero_le
  · exact le_rfl

/-- The function `f*` vanishes outside the unit interval. -/
theorem fstar_eq_zero [IsProbabilityMeasure μ] {r : ℝ} (hr : r ∉ Ioc 0 1) : fstar μ f r = 0 := by
  rw [fstar, tsum_eq_zero_iff]
  intro a
  refine indicator_of_notMem ?_ _
  rintro ⟨h1, h2⟩
  exact hr ⟨measureReal_nonneg.trans_lt h1, h2.trans measureReal_le_one⟩

/-- On the interval from `2⁻⁽ʲ⁺¹⁾` to `2⁻ʲ` the function `f*` is at most `D_{j+1}`. -/
theorem fstar_le_avgE [IsFiniteMeasure μ] (hf : Measurable f) {j : ℕ} {r : ℝ} (hr : (2 ^ (j + 1) : ℝ)⁻¹ < r) :
    fstar μ f r ≤ avgE μ f (j + 1) := by
  have h1 : ∫⁻ _ in Ioc (0 : ℝ) (2 ^ (j + 1))⁻¹, fstar μ f r ≤ ∫⁻ s in Ioc (0 : ℝ) (2 ^ (j + 1))⁻¹, fstar μ f s :=
    setLIntegral_mono' measurableSet_Ioc fun s hs => fstar_anti hf hs.1 (hs.2.trans hr.le)
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ofReal_half_pow] at h1
  have h2 : (2 : ℝ≥0∞) ^ (j + 1) * 2⁻¹ ^ (j + 1) = 1 := by
    rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero (by norm_num), one_pow]
  calc fstar μ f r = 2 ^ (j + 1) * (fstar μ f r * 2⁻¹ ^ (j + 1)) := by rw [mul_left_comm, h2, mul_one]
    _ ≤ avgE μ f (j + 1) := by rw [avgE]; gcongr

/-- **The estimate of Section 10.1.** The third moment is at most the sum of the numbers `v_{j+1} D_{j+1}³` with `v_j = 2⁻ʲ`. -/
theorem cube_le_sum [IsProbabilityMeasure μ] (hf : Measurable f) :
    ∫⁻ x, (f x : ℝ≥0∞) ^ (3 : ℝ) ∂μ ≤ ∑' j : ℕ, 2⁻¹ ^ (j + 1) * avgE μ f (j + 1) ^ (3 : ℝ) := by
  rw [← lintegral_fstar_cube hf]
  have h1 : ∫⁻ r, fstar μ f r ^ (3 : ℝ) = ∫⁻ r in Ioc (0 : ℝ) 1, fstar μ f r ^ (3 : ℝ) := by
    rw [← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun r => ?_
    by_cases hr : r ∈ Ioc (0 : ℝ) 1
    · rw [indicator_of_mem hr]
    · rw [indicator_of_notMem hr, fstar_eq_zero hr]; exact ENNReal.zero_rpow_of_pos (by norm_num)
  have h2 : Ioc (0 : ℝ) 1 = ⋃ j : ℕ, Ioc (2 ^ (j + 1) : ℝ)⁻¹ (2 ^ j)⁻¹ := by
    have := Ioc_eq_iUnion 0
    simpa only [pow_zero, inv_one, zero_add] using this
  rw [h1, h2]
  refine (lintegral_iUnion_le _ _).trans (tsum_le_tsum fun j => ?_)
  have h3 : ∫⁻ r in Ioc (2 ^ (j + 1) : ℝ)⁻¹ (2 ^ j)⁻¹, fstar μ f r ^ (3 : ℝ) ≤
      ∫⁻ _ in Ioc (2 ^ (j + 1) : ℝ)⁻¹ (2 ^ j)⁻¹, avgE μ f (j + 1) ^ (3 : ℝ) :=
    setLIntegral_mono' measurableSet_Ioc fun r hr => ENNReal.rpow_le_rpow (fstar_le_avgE hf hr.1) (by norm_num)
  refine h3.trans (le_of_eq ?_)
  rw [setLIntegral_const, Real.volume_Ioc, mul_comm]
  congr 1
  rw [show ((2 ^ j : ℝ)⁻¹ - (2 ^ (j + 1))⁻¹) = (2 ^ (j + 1) : ℝ)⁻¹ by rw [pow_succ]; field_simp; norm_num, ofReal_half_pow]

/-- The convergence of the sum of `2⁻ᴶ P_J R_J` implies (21), because `P_J R_J ≥ D_J³`. -/
theorem formula21_of_sum (b : ℕ) (h : ∑' J, 2⁻¹ ^ J * ((∑ j ∈ Finset.range (J + b + 1), avgE μ f j) *
    ∑ j ∈ Finset.range (J + b + 1), avgE μ f j ^ 2) ≠ ∞) : ∑' j, 2⁻¹ ^ j * avgE μ f j ^ (3 : ℝ) ≠ ∞ := by
  refine ne_top_of_le_ne_top h (tsum_le_tsum fun J => ?_)
  gcongr
  have h1 : J ∈ Finset.range (J + b + 1) := Finset.mem_range.2 (by omega)
  have h2 : avgE μ f J ^ (3 : ℝ) = avgE μ f J * avgE μ f J ^ 2 := by
    rw [← pow_succ']; exact_mod_cast ENNReal.rpow_natCast (avgE μ f J) 3
  rw [h2]
  exact mul_le_mul' (Finset.single_le_sum (f := fun j => avgE μ f j) (fun _ _ => zero_le) h1)
    (Finset.single_le_sum (f := fun j => avgE μ f j ^ 2) (fun _ _ => zero_le) h1)

/-- **The sum of the bounds converges exactly for a finite third moment.** -/
theorem sum_cost_iff [IsProbabilityMeasure μ] (hf : Measurable f) (b : ℕ) :
    ∑' J, 2⁻¹ ^ J * ((∑ j ∈ Finset.range (J + b + 1), avgE μ f j) * ∑ j ∈ Finset.range (J + b + 1), avgE μ f j ^ 2) ≠ ∞ ↔
      ∫⁻ x, (f x : ℝ≥0∞) ^ (3 : ℝ) ∂μ ≠ ∞ := by
  refine ⟨fun h => ?_, fun h => sum_cost_ne_top hf h b⟩
  refine ne_top_of_le_ne_top (formula21_of_sum b h) ((cube_le_sum hf).trans ?_)
  exact tsum_comp_le_tsum_of_injective (add_left_injective 1) fun j => 2⁻¹ ^ j * avgE μ f j ^ (3 : ℝ)

/-- **The single upper bound** `D_j ≤ 2^(j/3) ‖f‖₃`, by Hölder's inequality on the whole interval. -/
theorem avgE_le_crude [IsFiniteMeasure μ] (hf : Measurable f) (j : ℕ) :
    avgE μ f j ≤ (2 ^ j * ∫⁻ x, (f x : ℝ≥0∞) ^ (3 : ℝ) ∂μ) ^ (1 / (3 : ℝ)) := by
  have hpq : (3 : ℝ).HolderConjugate (3 / 2) := by rw [Real.holderConjugate_iff]; norm_num
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc (0 : ℝ) (2 ^ j)⁻¹)) hpq (f := fstar μ f) (g := fun _ => 1)
    measurable_fstar.aemeasurable measurable_const.aemeasurable
  have h2 : ∫⁻ r in Ioc (0 : ℝ) (2 ^ j)⁻¹, (fun _ => (1 : ℝ≥0∞)) r ^ (3 / 2 : ℝ) = 2⁻¹ ^ j := by
    simp only [ENNReal.one_rpow, setLIntegral_const, one_mul, Real.volume_Ioc, sub_zero]
    rw [← ofReal_half_pow]
  have h3 : ∫⁻ r in Ioc (0 : ℝ) (2 ^ j)⁻¹, fstar μ f r ^ (3 : ℝ) ≤ ∫⁻ x, (f x : ℝ≥0∞) ^ (3 : ℝ) ∂μ :=
    (setLIntegral_le_lintegral _ _).trans (lintegral_fstar_cube hf).le
  have h4 : (2 : ℝ≥0∞) ^ j * (2⁻¹ ^ j) ^ (1 / (3 / 2 : ℝ)) = (2 ^ j) ^ (1 / (3 : ℝ)) := by
    have h5 : (2⁻¹ ^ j : ℝ≥0∞) = 2 ^ (-(j : ℝ)) := by rw [ENNReal.rpow_neg, ENNReal.rpow_natCast, ENNReal.inv_pow]
    rw [h5, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ two_ne_zero (by norm_num)]
    congr 1; ring
  calc avgE μ f j = 2 ^ j * ∫⁻ r in Ioc (0 : ℝ) (2 ^ j)⁻¹, (fstar μ f * fun _ : ℝ => (1 : ℝ≥0∞)) r := by
        rw [avgE]; congr 1; exact lintegral_congr fun r => (mul_one _).symm
    _ ≤ 2 ^ j * ((∫⁻ x, (f x : ℝ≥0∞) ^ (3 : ℝ) ∂μ) ^ (1 / (3 : ℝ)) * (2⁻¹ ^ j) ^ (1 / (3 / 2 : ℝ))) := by
        rw [h2] at h1
        exact mul_le_mul' le_rfl (h1.trans (mul_le_mul' (ENNReal.rpow_le_rpow h3 (by norm_num)) le_rfl))
    _ = _ := by rw [mul_left_comm, h4, mul_comm, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]

/-- **With this bound for each `D_j` the sum of `2⁻ᴶ P_J R_J` diverges.** Here `N` stands for the third moment of `f`. -/
theorem sum_crude {N : ℝ≥0∞} (hN : N ≠ 0) (b : ℕ) :
    ∑' J, 2⁻¹ ^ J * ((∑ j ∈ Finset.range (J + b + 1), (2 ^ j * N) ^ (1 / (3 : ℝ))) *
      ∑ j ∈ Finset.range (J + b + 1), ((2 ^ j * N) ^ (1 / (3 : ℝ))) ^ 2) = ∞ := by
  refine top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) hN).ge.trans (tsum_le_tsum fun J => ?_))
  have h1 : J ∈ Finset.range (J + b + 1) := Finset.mem_range.2 (by omega)
  set a : ℕ → ℝ≥0∞ := fun j => (2 ^ j * N) ^ (1 / (3 : ℝ)) with ha
  have h2 : a J * a J ^ 2 = 2 ^ J * N := by
    rw [← pow_succ', ← ENNReal.rpow_natCast, ha]
    simp only
    rw [← ENNReal.rpow_mul]; norm_num
  calc N = 2⁻¹ ^ J * (2 ^ J * N) := by
        rw [← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero (by norm_num), one_pow, one_mul]
    _ = 2⁻¹ ^ J * (a J * a J ^ 2) := by rw [h2]
    _ ≤ _ := by
        refine mul_le_mul' le_rfl (mul_le_mul' ?_ ?_)
        · exact Finset.single_le_sum (f := a) (fun _ _ => zero_le) h1
        · exact Finset.single_le_sum (f := fun j => a j ^ 2) (fun _ _ => zero_le) h1

end Paper10
