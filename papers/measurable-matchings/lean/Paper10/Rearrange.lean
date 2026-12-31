import Paper10.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-!
# Paper 10: measuring the vertices of largest degree (Section 6.2)

`fstar μ f` is the decreasing rearrangement of an integer valued function `f` on the unit interval, and `avg μ f j` is the number `D_j`
of (17), the average of `fstar μ f` on the interval from `0` to `2⁻ʲ`. The main estimate is `setLIntegral_le`: if `μ(V) ≤ b 2⁻ʲ` with
`b ≥ 1`, then the integral of `f` over `V` is at most `b 2⁻ʲ D_j`.
-/

namespace Paper10

open MeasureTheory Set Function Filter
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℕ}

/-- The function `f*`: for each integer `a` it has the value `a` on the interval from `μ(f > a)` to `μ(f ≥ a)`. -/
noncomputable def fstar (μ : Measure X) (f : X → ℕ) (r : ℝ) : ℝ≥0∞ :=
  ∑' a : ℕ, (Ioc (μ.real {x | a < f x}) (μ.real {x | a ≤ f x})).indicator (fun _ => (a : ℝ≥0∞)) r

/-- The number `D_j` of (17). -/
noncomputable def avg (μ : Measure X) (f : X → ℕ) (j : ℕ) : ℝ := 2 ^ j * (∫⁻ r in Ioc (0 : ℝ) (2 ^ j)⁻¹, fstar μ f r).toReal

section

variable [IsFiniteMeasure μ]

theorem level_antitone : Antitone fun a : ℕ => μ.real {x | a ≤ f x} := fun _ _ h => measureReal_mono fun _ h' => h.trans h'

theorem level_tendsto (hf : Measurable f) : Tendsto (fun a : ℕ => μ.real {x | a ≤ f x}) atTop (𝓝 0) := by
  have h2 : ⋂ a : ℕ, {x | a ≤ f x} = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    exact absurd (mem_iInter.1 hx (f x + 1)) (Nat.not_succ_le_self _)
  have h3 := tendsto_measure_iInter_atTop (μ := μ) (s := fun a : ℕ => {x | a ≤ f x})
    (fun a => (measurableSet_le measurable_const hf).nullMeasurableSet) (fun a b hab x hx => hab.trans hx) ⟨0, by finiteness⟩
  rw [h2, measure_empty] at h3
  have h4 := (ENNReal.tendsto_toReal (by finiteness)).comp h3
  rwa [ENNReal.toReal_zero] at h4

/-- For `r > 0` the value `f*(r)` is the number of the integers `a ≥ 1` with `r ≤ μ(f ≥ a)`. -/
theorem fstar_eq (hf : Measurable f) {r : ℝ} (hr : 0 < r) :
    fstar μ f r = ∑' a : ℕ, if r ≤ μ.real {x | a + 1 ≤ f x} then (1 : ℝ≥0∞) else 0 := by
  classical
  have hex : ∃ a : ℕ, μ.real {x | a ≤ f x} < r := ((level_tendsto hf).eventually_lt_const hr).exists
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ a, r ≤ μ.real {x | a ≤ f x} ↔ a < K := by
    refine ⟨Nat.find hex, fun a => ⟨fun h => ?_, fun h => not_lt.1 (Nat.find_min hex h)⟩⟩
    by_contra h'
    exact absurd ((level_antitone (μ := μ) (f := f) (not_lt.1 h')).trans_lt (Nat.find_spec hex)) (not_lt.2 h)
  have h1 : fstar μ f r = ∑' a : ℕ, if a < K ∧ ¬a + 1 < K then (a : ℝ≥0∞) else 0 := by
    refine tsum_congr fun a => ?_
    rw [indicator_apply]
    refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
    rw [mem_Ioc, ← hK a, ← hK (a + 1), not_le, and_comm]
    rfl
  have h2 : (∑' a : ℕ, if r ≤ μ.real {x | a + 1 ≤ f x} then (1 : ℝ≥0∞) else 0) = ∑' a : ℕ, if a + 1 < K then (1 : ℝ≥0∞) else 0 :=
    tsum_congr fun a => ite_congr (propext (hK (a + 1))) (fun _ => rfl) fun _ => rfl
  rw [h1, h2, tsum_eq_single (K - 1), tsum_eq_sum (s := Finset.range (K - 1))]
  · rw [Finset.sum_congr rfl fun a ha => ite_eq_left (by have := Finset.mem_range.1 ha; omega), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    by_cases h : K = 0
    · subst h; simp
    · exact ite_eq_left ⟨by omega, by omega⟩
  · intro a ha
    exact ite_eq_right fun h => ha (Finset.mem_range.2 (by omega))
  · intro a ha
    exact ite_eq_right fun h => ha (by omega)

/-- The integral of `f*` from `0` to `v` is the sum of the numbers `min(v, μ(f ≥ a))` over all `a ≥ 1`. -/
theorem lintegral_fstar (hf : Measurable f) (v : ℝ) :
    ∫⁻ r in Ioc 0 v, fstar μ f r = ∑' a : ℕ, min (ENNReal.ofReal v) (μ {x | a + 1 ≤ f x}) := by
  have h1 : ∫⁻ r in Ioc 0 v, fstar μ f r =
      ∫⁻ r in Ioc 0 v, ∑' a : ℕ, (Iic (μ.real {x | a + 1 ≤ f x})).indicator (fun _ => (1 : ℝ≥0∞)) r := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    exact fstar_eq hf hr.1
  rw [h1, lintegral_tsum fun a => (measurable_const.indicator measurableSet_Iic).aemeasurable]
  refine tsum_congr fun a => ?_
  rw [lintegral_indicator measurableSet_Iic, setLIntegral_const, one_mul, Measure.restrict_apply measurableSet_Iic, inter_comm,
    Ioc_inter_Iic, Real.volume_Ioc, sub_zero, ENNReal.ofReal_min, measureReal_def, ENNReal.ofReal_toReal (by finiteness)]

/-- The integral of `f` over a set `V` is the sum of the numbers `μ(V ∩ {f ≥ a})` over all `a ≥ 1`. -/
theorem setLIntegral_eq_tsum (hf : Measurable f) (V : Set X) :
    ∫⁻ x in V, (f x : ℝ≥0∞) ∂μ = ∑' a : ℕ, μ ({x | a + 1 ≤ f x} ∩ V) := by
  have h1 : ∀ x, (f x : ℝ≥0∞) = ∑' a : ℕ, {x | a + 1 ≤ f x}.indicator (fun _ => (1 : ℝ≥0∞)) x := by
    intro x
    rw [tsum_eq_sum (s := Finset.range (f x))]
    · rw [Finset.sum_congr rfl fun a ha => indicator_of_mem (show a + 1 ≤ f x from Finset.mem_range.1 ha) _]
      simp
    · exact fun a ha => indicator_of_notMem (fun h => ha (Finset.mem_range.2 h)) _
  have hm : ∀ a : ℕ, MeasurableSet {x | a + 1 ≤ f x} := fun a => measurableSet_le measurable_const hf
  rw [lintegral_congr h1, lintegral_tsum fun a => (measurable_const.indicator (hm a)).aemeasurable]
  refine tsum_congr fun a => ?_
  rw [lintegral_indicator (hm a), setLIntegral_const, one_mul, Measure.restrict_apply (hm a)]

theorem lintegral_fstar_le (hf : Measurable f) (v : ℝ) : ∫⁻ r in Ioc 0 v, fstar μ f r ≤ ∫⁻ x, (f x : ℝ≥0∞) ∂μ := by
  have h := setLIntegral_eq_tsum (μ := μ) hf univ
  rw [Measure.restrict_univ] at h
  rw [lintegral_fstar hf, h]
  exact tsum_le_tsum fun a => (min_le_right _ _).trans (by rw [inter_univ])

/-- If `μ(V) ≤ b v` with `b ≥ 1`, then the integral of `f` over `V` is at most `b` times the integral of `f*` up to `v`. -/
theorem setLIntegral_le_fstar (hf : Measurable f) {V : Set X} {b v : ℝ} (hb : 1 ≤ b) (hV : μ.real V ≤ b * v) :
    ∫⁻ x in V, (f x : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal b * ∫⁻ r in Ioc 0 v, fstar μ f r := by
  rw [setLIntegral_eq_tsum hf, lintegral_fstar hf, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun a => ?_
  rw [mul_min]
  refine le_min ?_ ?_
  · rw [← ENNReal.ofReal_mul (by linarith)]
    exact (measure_mono inter_subset_right).trans ((ENNReal.le_ofReal_iff_toReal_le (by finiteness)
      (measureReal_nonneg.trans hV)).2 hV)
  · have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal b := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hb
    calc μ ({x | a + 1 ≤ f x} ∩ V) ≤ 1 * μ {x | a + 1 ≤ f x} := by rw [one_mul]; exact measure_mono inter_subset_left
      _ ≤ _ := by gcongr

theorem avg_nonneg (j : ℕ) : 0 ≤ avg μ f j := by unfold avg; positivity

/-- The integral of `f*` from `0` to `2⁻ʲ` is `2⁻ʲ D_j`. -/
theorem lintegral_eq_avg (hf : Measurable f) (hint : ∫⁻ x, (f x : ℝ≥0∞) ∂μ ≠ ∞) (j : ℕ) :
    ∫⁻ r in Ioc (0 : ℝ) (2 ^ j)⁻¹, fstar μ f r = ENNReal.ofReal ((2 ^ j)⁻¹ * avg μ f j) := by
  rw [avg, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul,
    ENNReal.ofReal_toReal ((lintegral_fstar_le hf _).trans_lt (lt_top_iff_ne_top.2 hint)).ne]

/-- If `μ(V) ≤ b v_j` and `b ≥ 1`, then the integral of `f` over `V` is at most `b v_j D_j`, where `v_j = 2⁻ʲ`. -/
theorem setLIntegral_le (hf : Measurable f) (hint : ∫⁻ x, (f x : ℝ≥0∞) ∂μ ≠ ∞) {V : Set X} {b : ℝ} {j : ℕ} (hb : 1 ≤ b)
    (hV : μ.real V ≤ b * (2 ^ j)⁻¹) : ∫⁻ x in V, (f x : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal (b * (2 ^ j)⁻¹ * avg μ f j) := by
  refine (setLIntegral_le_fstar hf hb hV).trans (le_of_eq ?_)
  rw [lintegral_eq_avg hf hint, ← ENNReal.ofReal_mul (by linarith), mul_assoc]

/-- The number `D_j` is at least `1` if `f ≥ 1`. -/
theorem one_le_avg [IsProbabilityMeasure μ] (hf : Measurable f) (hint : ∫⁻ x, (f x : ℝ≥0∞) ∂μ ≠ ∞) (h1 : ∀ x, 1 ≤ f x) (j : ℕ) :
    1 ≤ avg μ f j := by
  have h2 : ENNReal.ofReal (2 ^ j)⁻¹ ≤ ENNReal.ofReal ((2 ^ j)⁻¹ * avg μ f j) := by
    rw [← lintegral_eq_avg hf hint, lintegral_fstar hf]
    refine le_trans ?_ (le_tsum _ 0)
    rw [show {x | 0 + 1 ≤ f x} = univ from eq_univ_of_forall fun x => by simpa using h1 x, measure_univ]
    refine le_min le_rfl ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  have h3 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (avg_nonneg j))).1 h2
  have h4 : (0 : ℝ) < (2 ^ j)⁻¹ := by positivity
  nlinarith

/-- If `f ≤ d`, then `D_j ≤ d`. -/
theorem avg_le (hf : Measurable f) {d : ℕ} (hd : ∀ x, f x ≤ d) (j : ℕ) : avg μ f j ≤ d := by
  have h1 : ∫⁻ r in Ioc (0 : ℝ) (2 ^ j)⁻¹, fstar μ f r ≤ ENNReal.ofReal ((2 ^ j)⁻¹ * d) := by
    rw [lintegral_fstar hf, tsum_eq_sum (s := Finset.range d)]
    · refine (Finset.sum_le_sum fun a _ => min_le_left _ _).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm (_⁻¹ : ℝ), ENNReal.ofReal_mul (Nat.cast_nonneg d),
        ENNReal.ofReal_natCast]
    · intro a ha
      have h2 : {x | a + 1 ≤ f x} = ∅ := eq_empty_of_forall_notMem fun x hx =>
        ha (Finset.mem_range.2 (lt_of_lt_of_le (Nat.lt_of_succ_le hx) (hd x)))
      rw [h2, measure_empty]; simp
  have h2 : (∫⁻ r in Ioc (0 : ℝ) (2 ^ j)⁻¹, fstar μ f r).toReal ≤ (2 ^ j)⁻¹ * d := ENNReal.toReal_le_of_le_ofReal (by positivity) h1
  calc avg μ f j ≤ 2 ^ j * ((2 ^ j)⁻¹ * d) := by unfold avg; gcongr
    _ = d := by rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

end

end Paper10
