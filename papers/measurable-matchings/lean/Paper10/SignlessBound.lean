import Paper10.Coarea

/-!
# Paper 10: the lower bound for the signless Laplacian (first part of Proposition 12)

`signless_bound` is the estimate `⟨Q f, f⟩ ≥ (1 - c)² / (2 d) ‖f‖²` for all square-integrable functions `f`.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} [MeasurableEq X] {G : SimpleGraph X} {d : ℕ} {c : ℝ}

/-- The estimate for measurable functions. -/
theorem signless_bound_measurable [IsFiniteMeasure μ] (hG : R.IsGraph G) (hreg : ∀ x, deg G x = d) (hd : 0 < d) (hc : 0 ≤ c) (hc1 : c < 1)
    (hI : IndependentExpansion μ G c) {f : X → ℝ} (hfm : Measurable f) (hf : MemLp f 2 μ) :
    (1 - c) ^ 2 / (2 * d) * ∫ x, f x ^ 2 ∂μ ≤ (∫ e, endSum f e ^ 2 ∂edgeMeasure hG) / 2 := by
  set N := ∫ x, f x ^ 2 ∂μ with hN
  set Q := (∫ e, endSum f e ^ 2 ∂edgeMeasure hG) / 2 with hQ
  have hN0 : 0 ≤ N := integral_nonneg fun x => sq_nonneg _
  have hQ0 : 0 ≤ Q := div_nonneg (integral_nonneg fun e => sq_nonneg _) two_pos.le
  -- the functions on the edges
  have hs := memLp_endSum hG hreg hf
  have ha : MemLp (endSum fun x => |f x|) 2 (edgeMeasure hG) := memLp_endSum hG hreg hf.abs
  have h1 := memLp_fst hG hreg hf
  have h2 := memLp_snd hG hreg hf
  have hprod : Integrable (fun e : X × X => |endSum f e| * endSum (fun x => |f x|) e) (edgeMeasure hG) := hs.abs.integrable_mul ha
  have hdm : Measurable fun e : X × X => duration (f e.1) (f e.2) := by
    have m1 : Measurable fun e : X × X => f e.1 := hfm.comp measurable_fst
    have m2 : Measurable fun e : X × X => f e.2 := hfm.comp measurable_snd
    exact Measurable.ite (measurableSet_le measurable_const (m1.mul m2)) (m1.pow_const 2)
      (((m1.pow_const 2).sub (m2.pow_const 2)).max measurable_const)
  have hdle : ∀ a b : ℝ, duration a b ≤ a ^ 2 := fun a b => by
    rw [duration]; split_ifs
    · exact le_rfl
    · exact max_le (by linarith [sq_nonneg b]) (sq_nonneg a)
  have hdi : Integrable (fun e : X × X => duration (f e.1) (f e.2)) (edgeMeasure hG) :=
    h1.integrable_sq.mono' hdm.aestronglyMeasurable (Filter.Eventually.of_forall fun e => by
      rw [Real.norm_eq_abs, abs_of_nonneg (duration_nonneg _ _)]; exact hdle _ _)
  -- the estimate of the integral over time, in real numbers
  have h3 : N ≤ c * N + ∫ e, duration (f e.1) (f e.2) ∂edgeMeasure hG := by
    have h4 := norm_le_duration hG hreg hc hI hfm
    rw [← ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (Filter.Eventually.of_forall fun x => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hdi (Filter.Eventually.of_forall fun e => duration_nonneg _ _), ← ENNReal.ofReal_mul hc,
      ← ENNReal.ofReal_add (mul_nonneg hc hN0) (integral_nonneg fun e => duration_nonneg _ _)] at h4
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hc hN0) (integral_nonneg fun e => duration_nonneg _ _))).1 h4
  -- both directions together
  have h4 : 2 * ∫ e, duration (f e.1) (f e.2) ∂edgeMeasure hG ≤ ∫ e, |endSum f e| * endSum (fun x => |f x|) e ∂edgeMeasure hG := by
    have h5 : ∫ e, duration (f e.2) (f e.1) ∂edgeMeasure hG = ∫ e, duration (f e.1) (f e.2) ∂edgeMeasure hG :=
      integral_swap hG hreg (g := fun e => duration (f e.1) (f e.2))
    have h6 : Integrable (fun e : X × X => duration (f e.2) (f e.1)) (edgeMeasure hG) :=
      (measurePreserving_swap hG hreg).integrable_comp_of_integrable hdi
    rw [two_mul]
    nth_rw 2 [← h5]
    rw [← integral_add hdi h6]
    exact integral_mono (hdi.add h6) hprod fun e => duration_add_le _ _
  -- the Cauchy–Schwarz inequality
  have h5 := integral_mul_sq_le hG hreg (u := fun e => |endSum f e|) hs.abs ha
  have h6 := endSum_abs_le hG hreg hf
  simp only [sq_abs] at h5
  set P := ∫ e, |endSum f e| * endSum (fun x => |f x|) e ∂edgeMeasure hG
  set S := ∫ e, endSum (fun x => |f x|) e ^ 2 ∂edgeMeasure hG
  have hP : 2 * ((1 - c) * N) ≤ P := by linarith
  have hP0 : 0 ≤ (1 - c) * N := mul_nonneg (by linarith) hN0
  have h7 : (2 * ((1 - c) * N)) ^ 2 ≤ 2 * Q * (2 * (2 * d * N)) := by
    calc (2 * ((1 - c) * N)) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by linarith) hP 2
      _ ≤ 2 * Q * S := by rw [hQ]; linarith
      _ ≤ 2 * Q * (2 * (2 * d * N)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rcases eq_or_lt_of_le hN0 with h8 | h8
  · rw [← h8, mul_zero]; exact hQ0
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h9 : (1 - c) ^ 2 * N * N ≤ Q * (2 * d) * N := by nlinarith
    exact le_of_mul_le_mul_right h9 h8

/-- **Proposition 12, the estimate.** If `μ(I) ≤ c μ(N(I))` for all Borel independent sets `I`, with `0 ≤ c < 1`, then
`⟨Q f, f⟩ ≥ (1 - c)² / (2 d) ‖f‖²` for all square-integrable functions `f`. -/
theorem signless_bound [IsFiniteMeasure μ] (hG : R.IsGraph G) (hreg : ∀ x, deg G x = d) (hd : 0 < d) (hc : 0 ≤ c) (hc1 : c < 1)
    (hI : IndependentExpansion μ G c) {f : X → ℝ} (hf : MemLp f 2 μ) :
    (1 - c) ^ 2 / (2 * d) * ∫ x, f x ^ 2 ∂μ ≤ ∫ x, signless G f x * f x ∂μ := by
  rw [signless_inner hG hreg hf]
  -- a measurable representative
  obtain ⟨g, hg, hfg⟩ := hf.aestronglyMeasurable
  have h1 := signless_bound_measurable hG hreg hd hc hc1 hI hg.measurable (hf.ae_eq hfg)
  have h2 : ∫ x, f x ^ 2 ∂μ = ∫ x, g x ^ 2 ∂μ := integral_congr_ae (by filter_upwards [hfg] with x hx; rw [hx])
  have h3 : ∫ e, endSum f e ^ 2 ∂edgeMeasure hG = ∫ e, endSum g e ^ 2 ∂edgeMeasure hG :=
    integral_congr_ae (by filter_upwards [endSum_congr hG hreg hfg] with e he; rw [he])
  rwa [h2, h3]

end Paper10
