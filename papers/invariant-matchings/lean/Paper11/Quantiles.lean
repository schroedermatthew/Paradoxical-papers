import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.CDF

/-!
# Paper 11: quantiles (Section 11.1)

The quantile of a probability law on the line at `0 < u < 1` is the least `x` at which the distribution function is at least `u`. The quantile distance is the integral over
`0 < u < 1` of the absolute difference of two quantiles. It is also the integral of the absolute difference of the two distribution functions, and it is at most the expected
absolute difference in every coupling.
-/

namespace Paper11

open Set MeasureTheory ProbabilityTheory Filter Topology ENNReal

/-- The quantile. -/
noncomputable def quant (μ : Measure ℝ) (u : ℝ) : ℝ := sInf {x | u ≤ cdf μ x}

section Quant

variable (μ : Measure ℝ) {u : ℝ}

/-- For `0 < u < 1` the quantile is at most `x` exactly if the distribution function at `x` is at least `u`. -/
theorem quant_le_iff (h0 : 0 < u) (h1 : u < 1) (x : ℝ) : quant μ u ≤ x ↔ u ≤ cdf μ x := by
  have hne : {x | u ≤ cdf μ x}.Nonempty := by
    obtain ⟨x, hx⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds h1)).exists
    exact ⟨x, hx.le⟩
  have hbd : BddBelow {x | u ≤ cdf μ x} := by
    obtain ⟨y, hy⟩ := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds h0)).exists
    exact ⟨y, fun x hx => by_contra fun h => absurd (hx.trans ((monotone_cdf μ) (not_le.1 h).le)) (not_le.2 hy)⟩
  constructor
  · intro h
    refine le_trans ?_ (monotone_cdf μ h)
    have h2 : ∀ y ∈ Ioi (quant μ u), u ≤ cdf μ y := fun y hy => by
      obtain ⟨z, hz, hzy⟩ := exists_lt_of_csInf_lt hne hy
      exact le_trans hz (monotone_cdf μ hzy.le)
    have h3 : Tendsto (cdf μ) (𝓝[>] quant μ u) (𝓝 (cdf μ (quant μ u))) := ((cdf μ).right_continuous _).mono Ioi_subset_Ici_self
    exact ge_of_tendsto h3 (eventually_mem_nhdsWithin.mono h2)
  · exact fun h => csInf_le hbd h

/-- **The quantile is the least value** at which the distribution function is at least `u`. -/
theorem isLeast_quant (h0 : 0 < u) (h1 : u < 1) : IsLeast {x | u ≤ cdf μ x} (quant μ u) :=
  ⟨(quant_le_iff μ h0 h1 _).1 le_rfl, fun x hx => (quant_le_iff μ h0 h1 x).2 hx⟩

theorem monotoneOn_quant : MonotoneOn (quant μ) (Ioo 0 1) := fun _ hu _ hv huv =>
  (quant_le_iff μ hu.1 hu.2 _).2 (huv.trans ((quant_le_iff μ hv.1 hv.2 _).1 le_rfl))

theorem aemeasurable_quant : AEMeasurable (quant μ) (volume.restrict (Ioo 0 1)) := aemeasurable_restrict_of_monotoneOn measurableSet_Ioo (monotoneOn_quant μ)

end Quant

/-- **The quantile distance.** -/
noncomputable def qdist (μ ν : Measure ℝ) : ℝ≥0∞ := ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal |quant μ u - quant ν u|

/-- The absolute difference is the length of the set of thresholds with opposite outcomes. -/
theorem volume_opposite (a b : ℝ) : volume {x : ℝ | ¬ (a ≤ x ↔ b ≤ x)} = ENNReal.ofReal |a - b| := by
  have h1 : {x : ℝ | ¬ (a ≤ x ↔ b ≤ x)} = Ico (min a b) (max a b) := by
    ext x
    simp only [mem_ofPred_eq, mem_Ico, min_le_iff, lt_max_iff]
    by_cases h : a ≤ x <;> by_cases h' : b ≤ x <;> simp [h, h', not_lt.2, not_le.1]
  rw [h1, Real.volume_Ico, max_sub_min_eq_abs']

/-- The expected absolute difference is the integral over the thresholds of the probability of opposite outcomes. -/
theorem lintegral_abs_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ ω, ENNReal.ofReal |f ω - g ω| ∂P = ∫⁻ x, P {ω | ¬ (f ω ≤ x ↔ g ω ≤ x)} := by
  have hA : MeasurableSet {q : Ω × ℝ | f q.1 ≤ q.2} := measurableSet_le (hf.comp measurable_fst) measurable_snd
  have hB : MeasurableSet {q : Ω × ℝ | g q.1 ≤ q.2} := measurableSet_le (hg.comp measurable_fst) measurable_snd
  have hD : MeasurableSet {q : Ω × ℝ | ¬ (f q.1 ≤ q.2 ↔ g q.1 ≤ q.2)} := by
    have h1 : {q : Ω × ℝ | ¬ (f q.1 ≤ q.2 ↔ g q.1 ≤ q.2)} = ({q | f q.1 ≤ q.2} \ {q | g q.1 ≤ q.2}) ∪ ({q | g q.1 ≤ q.2} \ {q | f q.1 ≤ q.2}) := by
      ext q; simp only [mem_ofPred_eq, mem_union, Set.mem_sdiff]; tauto
    rw [h1]; exact (hA.diff hB).union (hB.diff hA)
  have h2 := Measure.prod_apply (μ := P) (ν := (volume : Measure ℝ)) hD
  have h3 := Measure.prod_apply_symm (μ := P) (ν := (volume : Measure ℝ)) hD
  rw [h2] at h3
  refine Eq.trans (lintegral_congr fun ω => ?_) h3
  exact (volume_opposite (f ω) (g ω)).symm

theorem volume_between {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (volume.restrict (Ioo (0 : ℝ) 1)) {u | ¬ (u ≤ a ↔ u ≤ b)} = ENNReal.ofReal |a - b| := by
  have h1 : {u : ℝ | ¬ (u ≤ a ↔ u ≤ b)} = Ioc (min a b) (max a b) := by
    ext x
    simp only [mem_ofPred_eq, mem_Ioc, le_max_iff, min_lt_iff]
    by_cases h : x ≤ a <;> by_cases h' : x ≤ b <;> simp [h, h', not_lt.2, not_le.1]
  rw [h1, Measure.restrict_apply measurableSet_Ioc]
  have h2 : Ioc (min a b) (max a b) ∩ Ioo 0 1 =ᵐ[volume] Ioc (min a b) (max a b) := by
    have h3 : Ioc (min a b) (max a b) ∩ Ioc 0 1 = Ioc (min a b) (max a b) :=
      inter_eq_left.2 (Ioc_subset_Ioc (le_min ha0 hb0) (max_le ha1 hb1))
    have h4 : Ioc (min a b) (max a b) ∩ Ioo 0 1 =ᵐ[volume] Ioc (min a b) (max a b) ∩ Ioc 0 1 := by
      filter_upwards [Ioo_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := 1)] with x hx
      exact and_congr_right fun _ => hx
    exact h4.trans (by rw [h3])
  rw [measure_congr h2, Real.volume_Ioc, max_sub_min_eq_abs']

/-- **The quantile distance is the integral of the absolute difference of the distribution functions.** -/
theorem qdist_eq (μ ν : Measure ℝ) : qdist μ ν = ∫⁻ x, ENNReal.ofReal |cdf μ x - cdf ν x| := by
  have hμ := aemeasurable_quant μ
  have hν := aemeasurable_quant ν
  have h1 : qdist μ ν = ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal |hμ.mk _ u - hν.mk _ u| := lintegral_congr_ae (by
    filter_upwards [hμ.ae_eq_mk, hν.ae_eq_mk] with u h h'
    rw [h, h'])
  rw [h1, lintegral_abs_sub hμ.measurable_mk hν.measurable_mk]
  refine lintegral_congr fun x => ?_
  rw [← volume_between (cdf_nonneg μ x) (cdf_le_one μ x) (cdf_nonneg ν x) (cdf_le_one ν x)]
  refine measure_congr ?_
  filter_upwards [hμ.ae_eq_mk, hν.ae_eq_mk, ae_restrict_mem measurableSet_Ioo] with u h h' hu
  refine not_congr ?_
  rw [← h, ← h']
  exact iff_congr (quant_le_iff μ hu.1 hu.2 x) (quant_le_iff ν hu.1 hu.2 x)

/-- **Every coupling bounds the quantile distance.** -/
theorem qdist_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    qdist (P.map f) (P.map g) ≤ ∫⁻ ω, ENNReal.ofReal |f ω - g ω| ∂P := by
  rw [qdist_eq, lintegral_abs_sub hf hg]
  refine lintegral_mono fun x => ?_
  have hA : MeasurableSet {ω | f ω ≤ x} := measurableSet_le hf measurable_const
  have hB : MeasurableSet {ω | g ω ≤ x} := measurableSet_le hg measurable_const
  rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply hf measurableSet_Iic, map_measureReal_apply hg measurableSet_Iic]
  have h1 : |P.real (f ⁻¹' Iic x) - P.real (g ⁻¹' Iic x)| ≤ P.real {ω | ¬ (f ω ≤ x ↔ g ω ≤ x)} := by
    have h2 : f ⁻¹' Iic x ⊆ (g ⁻¹' Iic x) ∪ {ω | ¬ (f ω ≤ x ↔ g ω ≤ x)} := fun ω h => by
      simp only [mem_union, mem_preimage, mem_Iic, mem_ofPred_eq] at h ⊢; tauto
    have h3 : g ⁻¹' Iic x ⊆ (f ⁻¹' Iic x) ∪ {ω | ¬ (f ω ≤ x ↔ g ω ≤ x)} := fun ω h => by
      simp only [mem_union, mem_preimage, mem_Iic, mem_ofPred_eq] at h ⊢; tauto
    have h4 := (measureReal_mono h2 (measure_ne_top P _)).trans (measureReal_union_le _ _)
    have h5 := (measureReal_mono h3 (measure_ne_top P _)).trans (measureReal_union_le _ _)
    rw [abs_le]; constructor <;> linarith
  exact (ENNReal.ofReal_le_ofReal h1).trans (ofReal_measureReal (measure_ne_top P _)).le

/-- The triangle inequality. -/
theorem qdist_triangle (μ ν ρ : Measure ℝ) : qdist μ ρ ≤ qdist μ ν + qdist ν ρ := by
  have hμ := aemeasurable_quant μ
  have hν := aemeasurable_quant ν
  have h1 : AEMeasurable (fun u => ENNReal.ofReal |quant μ u - quant ν u|) (volume.restrict (Ioo 0 1)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (continuous_abs.measurable.comp_aemeasurable (hμ.sub hν))
  rw [qdist, qdist, qdist, ← lintegral_add_left' h1]
  refine lintegral_mono fun u => ?_
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)

theorem qdist_comm (μ ν : Measure ℝ) : qdist μ ν = qdist ν μ := by simp only [qdist, abs_sub_comm]

/-- **Feeding the same uniform variable to the quantile gives the law.** -/
theorem map_quant (μ : Measure ℝ) [IsProbabilityMeasure μ] : (volume.restrict (Ioo (0 : ℝ) 1)).map (quant μ) = μ := by
  have hμ := aemeasurable_quant μ
  have h0 : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; simp⟩
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [Measure.map_apply_of_aemeasurable hμ measurableSet_Iic, ← ofReal_cdf μ x]
  have h2 : quant μ ⁻¹' Iic x =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] {u | u ≤ cdf μ x} := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact quant_le_iff μ hu.1 hu.2 x
  rw [measure_congr h2]
  have h3 := volume_between (le_refl (0 : ℝ)) zero_le_one (cdf_nonneg μ x) (cdf_le_one μ x)
  rw [zero_sub, abs_neg, abs_of_nonneg (cdf_nonneg μ x)] at h3
  rw [← h3]
  refine measure_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  simp [not_le.2 hu.1]

/-- The quantile of a translate. -/
theorem quant_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) {u : ℝ} (h0 : 0 < u) (h1 : u < 1) : quant (μ.map (· + a)) u = quant μ u + a := by
  have hm : Measurable fun x : ℝ => x + a := measurable_id.add_const a
  have h3 : ∀ x, cdf (μ.map (· + a)) x = cdf μ (x - a) := fun x => by
    rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply hm measurableSet_Iic]
    congr 1; ext y; simp [le_sub_iff_add_le]
  refine le_antisymm ?_ ?_
  · rw [quant_le_iff _ h0 h1, h3, add_sub_cancel_right]
    exact (quant_le_iff μ h0 h1 _).1 le_rfl
  · rw [← le_sub_iff_add_le, quant_le_iff μ h0 h1, ← h3]
    exact (quant_le_iff _ h0 h1 _).1 le_rfl

/-- The distance of two translates is the difference of the shifts. -/
theorem qdist_translate (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b : ℝ) : qdist (μ.map (· + a)) (μ.map (· + b)) = ENNReal.ofReal |a - b| := by
  have h1 : qdist (μ.map (· + a)) (μ.map (· + b)) = ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal |a - b| := setLIntegral_congr_fun measurableSet_Ioo fun u hu => by
    rw [quant_map_add μ a hu.1 hu.2, quant_map_add μ b hu.1 hu.2, add_sub_add_left_eq_sub]
  rw [h1, setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]

end Paper11
