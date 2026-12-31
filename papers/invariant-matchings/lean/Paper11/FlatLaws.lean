import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Paper11.Quantiles

/-!
# Paper 11: flat distributions (Section 11.1, Lemma 17)

If a uniform variable on a long interval is shifted by an independent bounded variable, then up to a small quantile distance the result is a translate of the uniform
law. So two mixtures of translates of a long interval are almost as close as their mean shifts.
-/

namespace Paper11

open Set MeasureTheory ProbabilityTheory Filter Topology ENNReal

/-- The uniform law on the interval from `0` to `N`. -/
noncomputable def unif (N : ℝ) : Measure ℝ := (ENNReal.ofReal N)⁻¹ • volume.restrict (Ioc 0 N)

theorem isProbabilityMeasure_unif {N : ℝ} (hN : 0 < N) : IsProbabilityMeasure (unif N) := ⟨by
  rw [unif, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by rw [Ne, ENNReal.ofReal_eq_zero]; exact not_le.2 hN) ENNReal.ofReal_ne_top⟩

/-- The law of `U + S`, where `S` has the value `σ i` with probability `w i` and is independent of `U`. -/
noncomputable def mix {ι : Type*} [Fintype ι] (w σ : ι → ℝ) (U : Measure ℝ) : Measure ℝ := ∑ i, ENNReal.ofReal (w i) • U.map (· + σ i)

section Mix

variable {ι : Type*} [Fintype ι] {w σ : ι → ℝ} {U : Measure ℝ}

theorem isProbabilityMeasure_mix [IsProbabilityMeasure U] (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) : IsProbabilityMeasure (mix w σ U) := ⟨by
  rw [mix, sum_apply]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hw i, h1, ENNReal.ofReal_one]⟩

theorem cdf_mix [IsProbabilityMeasure U] (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (x : ℝ) : cdf (mix w σ U) x = ∑ i, w i * cdf U (x - σ i) := by
  have := isProbabilityMeasure_mix (σ := σ) (U := U) hw h1
  have h2 : ∀ i, (U.map (· + σ i)) (Iic x) = ENNReal.ofReal (cdf U (x - σ i)) := fun i => by
    rw [ofReal_cdf, Measure.map_apply (measurable_add_const _) measurableSet_Iic]
    congr 1; ext y; simp [le_sub_iff_add_le]
  have h3 : ENNReal.ofReal (cdf (mix w σ U) x) = ENNReal.ofReal (∑ i, w i * cdf U (x - σ i)) := by
    rw [ofReal_cdf, mix, sum_apply, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hw i) (cdf_nonneg _ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_apply, h2, smul_eq_mul, ENNReal.ofReal_mul (hw i)]
  exact (ENNReal.ofReal_eq_ofReal_iff (cdf_nonneg _ _) (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (cdf_nonneg _ _))).1 h3

/-- The law of the variables on the product space of the values of `S` and the line. -/
theorem map_prod_mix [IsProbabilityMeasure U] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {φ : ℝ → ℝ} (hφ : Measurable φ) :
    ((∑ i, ENNReal.ofReal (w i) • Measure.dirac i : Measure ι).prod U).map (fun q => φ q.2 + σ q.1) = mix w σ (U.map φ) := by
  have hm : Measurable fun q : ι × ℝ => φ q.2 + σ q.1 := (hφ.comp measurable_snd).add ((measurable_of_countable σ).comp measurable_fst)
  ext A hA
  rw [Measure.map_apply hm hA, Measure.prod_apply (hm hA), lintegral_finsetSum_measure, mix, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_apply, Measure.map_map (measurable_add_const _) hφ, Measure.map_apply ((measurable_add_const _).comp hφ) hA]
  rfl

end Mix

theorem cdf_unif {N : ℝ} (hN : 0 < N) (x : ℝ) : cdf (unif N) x = (max x 0 - max (x - N) 0) / N := by
  have := isProbabilityMeasure_unif hN
  have h1 : Ioc 0 N ∩ Iic x = Ioc 0 (min N x) := Ioc_inter_Iic _ _ _
  have h2 : ENNReal.ofReal (cdf (unif N) x) = ENNReal.ofReal ((max x 0 - max (x - N) 0) / N) := by
    rw [ofReal_cdf, unif, smul_apply, Measure.restrict_apply measurableSet_Iic, inter_comm, h1, Real.volume_Ioc, sub_zero, smul_eq_mul,
      ENNReal.ofReal_div_of_pos hN, ENNReal.div_eq_inv_mul]
    congr 1
    rcases le_total x 0 with h | h
    · rw [max_eq_right h, max_eq_right (by linarith), sub_zero, ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero]
      exact (min_le_right _ _).trans h
    · rcases le_total x N with h' | h'
      · rw [max_eq_left h, max_eq_right (by linarith), min_eq_right h', sub_zero]
      · rw [max_eq_left h, max_eq_left (by linarith), min_eq_left h']; congr 1; ring
  have h3 : max (x - N) 0 ≤ max x 0 := max_le_max (by linarith) le_rfl
  exact (ENNReal.ofReal_eq_ofReal_iff (cdf_nonneg _ _) (div_nonneg (by linarith) hN.le)).1 h2

/-! ### Lemma 17 -/

section Flat

variable {ι : Type*} [Fintype ι] {w σ : ι → ℝ} {R N : ℝ}

/-- The function `H(x) = E (x - S)₊ - (x - a₀)₊`. -/
noncomputable def ramp (w σ : ι → ℝ) (x : ℝ) : ℝ := ∑ i, w i * max (x - σ i) 0 - max (x - ∑ i, w i * σ i) 0

theorem sum_shift (h1 : ∑ i, w i = 1) (x : ℝ) : ∑ i, w i * (x - σ i) = x - ∑ i, w i * σ i := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul]

theorem ramp_nonneg (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (x : ℝ) : 0 ≤ ramp w σ x := by
  rw [ramp, sub_nonneg, ← sum_shift h1]
  refine max_le (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hw i)) ?_
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (le_max_right _ _)

theorem abs_mean_le (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (hσ : ∀ i, |σ i| ≤ R) : |∑ i, w i * σ i| ≤ R := by
  calc |∑ i, w i * σ i| ≤ ∑ i, |w i * σ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, w i * R := Finset.sum_le_sum fun i _ => by rw [abs_mul, abs_of_nonneg (hw i)]; exact mul_le_mul_of_nonneg_left (hσ i) (hw i)
    _ = R := by rw [← Finset.sum_mul, h1, one_mul]

theorem ramp_eq_zero (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (hσ : ∀ i, |σ i| ≤ R) {x : ℝ} (hx : R ≤ |x|) : ramp w σ x = 0 := by
  have h2 := abs_le.1 (abs_mean_le hw h1 hσ)
  rcases le_abs'.1 hx with h | h
  · have h3 : ∀ i, max (x - σ i) 0 = 0 := fun i => max_eq_right (by have := (abs_le.1 (hσ i)).1; linarith)
    rw [ramp, max_eq_right (by linarith)]
    simp only [h3, mul_zero, Finset.sum_const_zero, sub_zero]
  · have h3 : ∀ i, max (x - σ i) 0 = x - σ i := fun i => max_eq_left (by have := (abs_le.1 (hσ i)).2; linarith)
    rw [ramp, max_eq_left (by linarith)]
    simp only [h3]
    rw [sum_shift h1, sub_self]

theorem continuous_ramp : Continuous (ramp w σ) :=
  (continuous_finsetSum _ fun _ _ => continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)).sub
    ((continuous_id.sub continuous_const).max continuous_const)

theorem integral_ramp_one {s : ℝ} (hs : |s| ≤ R) : ∫ x in (-R)..R, max (x - s) 0 = (R - s) ^ 2 / 2 := by
  have hs' := abs_le.1 hs
  have hc : Continuous fun x : ℝ => max (x - s) 0 := (continuous_id.sub continuous_const).max continuous_const
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-R) s) (hc.intervalIntegrable s R)]
  have h1 : ∫ x in (-R)..s, max (x - s) 0 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => ?_]
    · simp
    · rw [uIcc_of_le hs'.1] at hx
      exact max_eq_right (by linarith [hx.2])
  have h2 : ∫ x in s..R, max (x - s) 0 = ∫ x in s..R, (x - s) := intervalIntegral.integral_congr fun x hx => by
    rw [uIcc_of_le hs'.2] at hx
    exact max_eq_left (by linarith [hx.1])
  have h3 : ∫ x in s..R, (x - s) = (∫ x in s..R, x) - ∫ _ in s..R, s :=
    intervalIntegral.integral_sub (f := fun x => x) (g := fun _ => s) (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
  rw [h1, h2, zero_add, h3, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem integral_ramp (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (hσ : ∀ i, |σ i| ≤ R) :
    ∫ x in (-R)..R, ramp w σ x = (∑ i, w i * (σ i - ∑ j, w j * σ j) ^ 2) / 2 := by
  have hc : ∀ s : ℝ, Continuous fun x : ℝ => max (x - s) 0 := fun s => (continuous_id.sub continuous_const).max continuous_const
  have h2 : ∫ x in (-R)..R, ramp w σ x = ∑ i, w i * ((R - σ i) ^ 2 / 2) - (R - ∑ i, w i * σ i) ^ 2 / 2 := by
    have h3 : ∫ x in (-R)..R, ramp w σ x = (∫ x in (-R)..R, ∑ i, w i * max (x - σ i) 0) - ∫ x in (-R)..R, max (x - ∑ i, w i * σ i) 0 :=
      intervalIntegral.integral_sub (f := fun x => ∑ i, w i * max (x - σ i) 0) (g := fun x => max (x - ∑ i, w i * σ i) 0)
        ((continuous_finsetSum _ fun i _ => continuous_const.mul (hc _)).intervalIntegrable _ _) ((hc _).intervalIntegrable _ _)
    have h4 : ∫ x in (-R)..R, ∑ i, w i * max (x - σ i) 0 = ∑ i, ∫ x in (-R)..R, w i * max (x - σ i) 0 :=
      intervalIntegral.integral_finsetSum (f := fun i x => w i * max (x - σ i) 0) fun i _ => (continuous_const.mul (hc _)).intervalIntegrable _ _
    rw [h3, h4, integral_ramp_one (abs_mean_le hw h1 hσ)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_ramp_one (hσ i)]
  rw [h2]
  set a := ∑ i, w i * σ i with ha
  have h3 : ∑ i, w i * ((R - σ i) ^ 2 / 2) = (R ^ 2 - 2 * R * a + ∑ i, w i * σ i ^ 2) / 2 := by
    have h4 : ∀ i, w i * ((R - σ i) ^ 2 / 2) = (R ^ 2 * w i - 2 * R * (w i * σ i) + w i * σ i ^ 2) / 2 := fun i => by ring
    simp only [h4, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, mul_one, ← ha]
  have h5 : ∑ i, w i * (σ i - a) ^ 2 = ∑ i, w i * σ i ^ 2 - a ^ 2 := by
    have h4 : ∀ i, w i * (σ i - a) ^ 2 = w i * σ i ^ 2 - 2 * a * (w i * σ i) + a ^ 2 * w i := fun i => by ring
    simp only [h4, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, mul_one, ← ha]
    ring
  rw [h3, h5]; ring

/-- **Lemma 17 (flat distributions).** Let `S` have the values `σ i` with probabilities `w i` in the interval from `-R` to `R`, with mean `a₀`, and let `U` be independent and
uniform on the interval from `0` to `N > 2 R`. The quantile distance of the laws of `U + S` and `U + a₀` is `Var(S) / N ≤ R² / N`. -/
theorem lemma17 (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (hσ : ∀ i, |σ i| ≤ R) (hN : 2 * R < N) :
    qdist (mix w σ (unif N)) ((unif N).map (· + ∑ i, w i * σ i)) = ENNReal.ofReal ((∑ i, w i * (σ i - ∑ j, w j * σ j) ^ 2) / N) ∧
      (∑ i, w i * (σ i - ∑ j, w j * σ j) ^ 2) / N ≤ R ^ 2 / N := by
  have hR : 0 ≤ R := (abs_nonneg _).trans (abs_mean_le hw h1 hσ)
  have hN0 : 0 < N := by linarith
  have := isProbabilityMeasure_unif hN0
  set a := ∑ i, w i * σ i with ha
  have hcdf : ∀ x, cdf (mix w σ (unif N)) x - cdf ((unif N).map (· + a)) x = (ramp w σ x - ramp w σ (x - N)) / N := fun x => by
    have h2 : cdf ((unif N).map (· + a)) x = cdf (unif N) (x - a) := by
      rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply (measurable_add_const _) measurableSet_Iic]
      congr 1; ext y; simp [le_sub_iff_add_le]
    rw [cdf_mix hw h1, h2, cdf_unif hN0, ramp, ramp, ← ha]
    have h3 : ∀ i, w i * cdf (unif N) (x - σ i) = (w i * max (x - σ i) 0 - w i * max (x - N - σ i) 0) / N := fun i => by
      rw [cdf_unif hN0, show x - σ i - N = x - N - σ i by ring]; ring
    simp only [h3, ← Finset.sum_div, Finset.sum_sub_distrib]
    rw [show x - a - N = x - N - a by ring]; ring
  have habs : ∀ x, |cdf (mix w σ (unif N)) x - cdf ((unif N).map (· + a)) x| = (ramp w σ x + ramp w σ (x - N)) / N := fun x => by
    rw [hcdf, abs_div, abs_of_pos hN0]
    congr 1
    have h2 := ramp_nonneg (σ := σ) hw h1 x
    have h3 := ramp_nonneg (σ := σ) hw h1 (x - N)
    by_cases hx : R ≤ |x|
    · rw [ramp_eq_zero hw h1 hσ hx, zero_sub, abs_neg, abs_of_nonneg h3, zero_add]
    · have hx' : R ≤ |x - N| := by
        rw [not_le] at hx
        have h4 := (abs_lt.1 hx).2
        rw [abs_of_neg (by linarith)]; linarith
      rw [ramp_eq_zero hw h1 hσ hx', sub_zero, add_zero, abs_of_nonneg h2]
  have hint : ∫⁻ x, ENNReal.ofReal (ramp w σ x) = ENNReal.ofReal ((∑ i, w i * (σ i - a) ^ 2) / 2) := by
    rw [← integral_ramp hw h1 hσ, intervalIntegral.integral_of_le (by linarith), ofReal_integral_eq_lintegral_ofReal]
    · rw [← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ Ioc (-R) R
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, ramp_eq_zero hw h1 hσ, ENNReal.ofReal_zero]
        by_contra h
        rw [not_le] at h
        exact hx ⟨(abs_lt.1 h).1, (abs_lt.1 h).2.le⟩
    · exact (continuous_ramp.integrableOn_Icc (a := -R) (b := R)).mono_set Ioc_subset_Icc_self
    · exact Eventually.of_forall fun x => ramp_nonneg hw h1 x
  have hv : 0 ≤ (∑ i, w i * (σ i - a) ^ 2) / 2 := div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)) two_pos.le
  constructor
  · rw [qdist_eq]
    simp only [habs]
    have h4 : ∀ x, ENNReal.ofReal ((ramp w σ x + ramp w σ (x - N)) / N) = ENNReal.ofReal N⁻¹ * (ENNReal.ofReal (ramp w σ x) + ENNReal.ofReal (ramp w σ (x - N))) := fun x => by
      rw [← ENNReal.ofReal_add (ramp_nonneg hw h1 _) (ramp_nonneg hw h1 _), ← ENNReal.ofReal_mul (inv_nonneg.2 hN0.le), div_eq_inv_mul]
    have hm : Measurable fun x => ENNReal.ofReal (ramp w σ x) := ENNReal.measurable_ofReal.comp continuous_ramp.measurable
    have hm' : Measurable fun x => ENNReal.ofReal (ramp w σ (x - N)) := hm.comp (measurable_sub_const N)
    have h5 := lintegral_const_mul (μ := volume) (ENNReal.ofReal N⁻¹) (f := fun x => ENNReal.ofReal (ramp w σ x) + ENNReal.ofReal (ramp w σ (x - N))) (hm.add hm')
    have h6 := lintegral_add_left (μ := volume) hm fun x => ENNReal.ofReal (ramp w σ (x - N))
    simp only [h4]
    rw [h5, h6, lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (ramp w σ x)) N, hint,
      ← ENNReal.ofReal_add hv hv, ← ENNReal.ofReal_mul (inv_nonneg.2 hN0.le)]
    congr 1; ring
  · refine div_le_div_of_nonneg_right ?_ hN0.le
    have h5 : ∑ i, w i * (σ i - a) ^ 2 = ∑ i, w i * σ i ^ 2 - a ^ 2 := by
      have h4 : ∀ i, w i * (σ i - a) ^ 2 = w i * σ i ^ 2 - 2 * a * (w i * σ i) + a ^ 2 * w i := fun i => by ring
      simp only [h4, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, mul_one, ← ha]
      ring
    have h6 : ∑ i, w i * σ i ^ 2 ≤ ∑ i, w i * R ^ 2 := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 (hσ i)).1 (abs_le.1 (hσ i)).2) (hw i)
    rw [← Finset.sum_mul, h1, one_mul] at h6
    rw [h5]; nlinarith [sq_nonneg a]

/-- **Two mixtures of translates of a long interval.** The distance is at most the difference of the mean shifts plus `2 R² / N`. -/
theorem qdist_mix_le {ι' : Type*} [Fintype ι'] {w' σ' : ι' → ℝ} (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (hσ : ∀ i, |σ i| ≤ R) (hw' : ∀ i, 0 ≤ w' i)
    (h1' : ∑ i, w' i = 1) (hσ' : ∀ i, |σ' i| ≤ R) (hN : 2 * R < N) :
    qdist (mix w σ (unif N)) (mix w' σ' (unif N)) ≤ ENNReal.ofReal (|∑ i, w i * σ i - ∑ i, w' i * σ' i| + 2 * R ^ 2 / N) := by
  have hR : 0 ≤ R := (abs_nonneg _).trans (abs_mean_le hw h1 hσ)
  have hN0 : 0 < N := by linarith
  have := isProbabilityMeasure_unif hN0
  have h2 := lemma17 hw h1 hσ hN
  have h3 := lemma17 hw' h1' hσ' hN
  have h4 : 0 ≤ R ^ 2 / N := div_nonneg (sq_nonneg _) hN0.le
  calc qdist (mix w σ (unif N)) (mix w' σ' (unif N))
      ≤ qdist (mix w σ (unif N)) ((unif N).map (· + ∑ i, w i * σ i)) + (qdist ((unif N).map (· + ∑ i, w i * σ i)) ((unif N).map (· + ∑ i, w' i * σ' i)) +
          qdist ((unif N).map (· + ∑ i, w' i * σ' i)) (mix w' σ' (unif N))) := (qdist_triangle _ _ _).trans (add_le_add le_rfl (qdist_triangle _ _ _))
    _ ≤ ENNReal.ofReal (R ^ 2 / N) + (ENNReal.ofReal |∑ i, w i * σ i - ∑ i, w' i * σ' i| + ENNReal.ofReal (R ^ 2 / N)) := by
      rw [h2.1, qdist_translate, qdist_comm, h3.1]
      exact add_le_add (ENNReal.ofReal_le_ofReal h2.2) (add_le_add le_rfl (ENNReal.ofReal_le_ofReal h3.2))
    _ = _ := by
      rw [← ENNReal.ofReal_add (abs_nonneg _) h4, ← ENNReal.ofReal_add h4 (add_nonneg (abs_nonneg _) h4)]
      congr 1; ring

/-- The midpoint of the interval of length `N / M` that contains the point. -/
noncomputable def midpt (N : ℝ) (M : ℕ) (x : ℝ) : ℝ := (⌈x * (M / N)⌉ - 1 / 2) * (N / M)

theorem measurable_midpt (N : ℝ) (M : ℕ) : Measurable (midpt N M) :=
  (((measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp (Int.measurable_ceil.comp (measurable_id.mul_const _))).sub_const _).mul_const _

theorem abs_midpt_sub (hN : 0 < N) {M : ℕ} (hM : 0 < M) (x : ℝ) : |midpt N M x - x| ≤ N / M / 2 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : 0 < N / M := div_pos hN hM'
  have h2 := Int.le_ceil (x * (M / N))
  have h3 := Int.ceil_lt_add_one (x * (M / N))
  have h4 : x = x * (M / N) * (N / M) := by field_simp
  have h5 : midpt N M x - x = (⌈x * (M / N)⌉ - 1 / 2 - x * (M / N)) * (N / M) := by rw [midpt, sub_mul _ (x * (M / N)), ← h4]
  rw [h5, abs_mul, abs_of_pos h1]
  have h6 : |(⌈x * (M / N)⌉ : ℝ) - 1 / 2 - x * (M / N)| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  calc _ ≤ 1 / 2 * (N / M) := mul_le_mul_of_nonneg_right h6 h1.le
    _ = _ := by ring

/-- The law of the midpoints of `M` equal intervals with equal probabilities. -/
noncomputable def mids (N : ℝ) (M : ℕ) : Measure ℝ := (unif N).map (midpt N M)

/-- **Replacing the uniform variable by midpoints** costs at most half the length of an interval. -/
theorem qdist_mids (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (hN : 0 < N) {M : ℕ} (hM : 0 < M) :
    qdist (mix w σ (mids N M)) (mix w σ (unif N)) ≤ ENNReal.ofReal (N / M / 2) := by
  let : MeasurableSpace ι := ⊤
  have : DiscreteMeasurableSpace ι := ⟨fun _ => trivial⟩
  have := isProbabilityMeasure_unif hN
  let P : Measure (ι × ℝ) := (∑ i, ENNReal.ofReal (w i) • Measure.dirac i : Measure ι).prod (unif N)
  have h2 : IsProbabilityMeasure (∑ i, ENNReal.ofReal (w i) • Measure.dirac i : Measure ι) := ⟨by
    rw [sum_apply]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hw i, h1, ENNReal.ofReal_one]⟩
  have hs : Measurable fun q : ι × ℝ => σ q.1 := (measurable_of_countable σ).comp measurable_fst
  have h3 : P.map (fun q => midpt N M q.2 + σ q.1) = mix w σ (mids N M) := map_prod_mix (measurable_midpt N M)
  have h4 : P.map (fun q => q.2 + σ q.1) = mix w σ (unif N) := by
    have h5 := map_prod_mix (w := w) (σ := σ) (U := unif N) measurable_id
    rw [Measure.map_id] at h5; exact h5
  rw [← h3, ← h4]
  refine (qdist_le (((measurable_midpt N M).comp measurable_snd).add hs) (measurable_snd.add hs)).trans ?_
  calc ∫⁻ q, ENNReal.ofReal |midpt N M q.2 + σ q.1 - (q.2 + σ q.1)| ∂P ≤ ∫⁻ _, ENNReal.ofReal (N / M / 2) ∂P := lintegral_mono fun q => by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [add_sub_add_right_eq_sub]; exact abs_midpt_sub hN hM q.2
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- **The two mixtures with midpoints.** The bound increases by at most `N / M`. -/
theorem qdist_mix_mids {ι' : Type*} [Fintype ι'] {w' σ' : ι' → ℝ} (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (hσ : ∀ i, |σ i| ≤ R) (hw' : ∀ i, 0 ≤ w' i)
    (h1' : ∑ i, w' i = 1) (hσ' : ∀ i, |σ' i| ≤ R) (hN : 2 * R < N) {M : ℕ} (hM : 0 < M) :
    qdist (mix w σ (mids N M)) (mix w' σ' (mids N M)) ≤ ENNReal.ofReal (|∑ i, w i * σ i - ∑ i, w' i * σ' i| + (2 * R ^ 2 / N + N / M)) := by
  have hR : 0 ≤ R := (abs_nonneg _).trans (abs_mean_le hw h1 hσ)
  have hN0 : 0 < N := by linarith
  have h4 : 0 ≤ 2 * R ^ 2 / N := div_nonneg (by positivity) hN0.le
  have h5 : 0 ≤ N / M / 2 := by positivity
  calc _ ≤ qdist (mix w σ (mids N M)) (mix w σ (unif N)) + (qdist (mix w σ (unif N)) (mix w' σ' (unif N)) + qdist (mix w' σ' (unif N)) (mix w' σ' (mids N M))) :=
        (qdist_triangle _ _ _).trans (add_le_add le_rfl (qdist_triangle _ _ _))
    _ ≤ ENNReal.ofReal (N / M / 2) + (ENNReal.ofReal (|∑ i, w i * σ i - ∑ i, w' i * σ' i| + 2 * R ^ 2 / N) + ENNReal.ofReal (N / M / 2)) :=
        add_le_add (qdist_mids hw h1 hN0 hM) (add_le_add (qdist_mix_le hw h1 hσ hw' h1' hσ' hN) (by rw [qdist_comm]; exact qdist_mids hw' h1' hN0 hM))
    _ = _ := by
      rw [← ENNReal.ofReal_add (add_nonneg (abs_nonneg _) h4) h5, ← ENNReal.ofReal_add h5 (add_nonneg (add_nonneg (abs_nonneg _) h4) h5)]
      congr 1; ring

end Flat

end Paper11
