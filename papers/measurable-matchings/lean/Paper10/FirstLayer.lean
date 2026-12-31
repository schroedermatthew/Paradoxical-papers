import Paper10.GeneralCase

/-!
# Paper 10. The first-layer comparison in Section 9.1

Use the decaying test with a single layer and factor 1/d. On this layer the contribution
of one inward neighbor cancels the upper bound for all other neighbors. Thus the energy
is at most (1 - 1/d) times the cut. Subtracting the mean costs a term quadratic in the
measure of the initial set.
-/

namespace Paper10

open MeasureTheory Set Function Filter
open scoped ENNReal

variable {X : Type*} {G : SimpleGraph X} {U : Set X} {d : ℕ} {x : X}

/-- One on the initial set, 1/d on the first layer and zero elsewhere. -/
noncomputable def firstLayerTest (G : SimpleGraph X) (U : Set X) (d : ℕ) : X → ℝ :=
  decay G U (plateau U (1 / d)) 1 (1 / d) 1

private theorem firstLayer_mem (hx : x ∈ U) : firstLayerTest G U d x = 1 := by
  rw [firstLayerTest, decay_of_mem hx, plateau, ite_eq_left hx]

private theorem firstLayer_layer (hx : x ∈ layer G U 1) : firstLayerTest G U d x = 1 / d := by
  rw [firstLayerTest, decay_of_succ (j := 0) hx le_rfl, zero_add, pow_one, one_mul]

private theorem firstLayer_out (hx : x ∉ U) (hw : x ∉ layer G U 1) : firstLayerTest G U d x = 0 := by
  refine decay_of_notMem ?_
  intro j hj
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
  · exact hx
  · exact hw

private theorem plateau_one {t : ℝ} (x : X) (hx : x ∈ U) : plateau U t x = 1 := by
  rw [plateau, ite_eq_left hx]

/-- On the first layer the inward contribution to the Laplacian is at most 1/d - 1
and the remaining d - 1 contributions are at most 1/d each. -/
theorem lap_firstLayer_le_zero (hfin : ∀ x, (G.neighborSet x).Finite) (hd : 2 ≤ d)
    (hreg : ∀ x, deg G x = d) (hx : x ∈ layer G U 1) :
    lap G (firstLayerTest G U d) x ≤ 0 := by
  have hd' : (1 : ℝ) < d := by exact_mod_cast (show 1 < d from hd)
  have ht : 0 < 1 / (d : ℝ) := by positivity
  have ht1 : 1 / (d : ℝ) < 1 := (div_lt_one (by linarith)).2 hd'
  have h := lap_decay_of_layer (h := plateau U (1 / d)) (j := 0) (J := 1) hfin hreg one_pos ht ht1
    (fun y hy => (plateau_one y hy).ge) (fun y hy _ _ _ => plateau_one y hy) le_rfl hx
  refine h.trans (le_of_eq ?_)
  rw [one_div_one_div, zero_add, pow_one, ite_eq_left rfl, pow_succ _ 1, pow_one]
  have hd0 : (0 : ℝ) < d := by linarith
  field_simp
  ring

private theorem firstLayer_bounds (hd : 2 ≤ d) (x : X) :
    0 ≤ firstLayerTest G U d x ∧ firstLayerTest G U d x ≤ 1 ∧
      firstLayerTest G U d x ≤ U.indicator 1 x + (layer G U 1).indicator 1 x := by
  by_cases hx : x ∈ U
  · have hw : x ∉ layer G U 1 := fun h => h.2 hx
    simp [firstLayer_mem hx, hx, hw]
  by_cases hw : x ∈ layer G U 1
  · have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have ht : 1 / (d : ℝ) ≤ 1 := (div_le_one (by linarith)).2 hd'
    rw [firstLayer_layer hw, indicator_of_notMem hx, indicator_of_mem hw, zero_add]
    exact ⟨by positivity, ht, ht⟩
  simp [firstLayer_out hx hw, hx, hw]

variable [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} [MeasurableEq X]

private theorem measurable_firstLayer (hG : R.IsGraph G) (hU : MeasurableSet U) :
    Measurable (firstLayerTest G U d) := by
  have hp : Measurable (plateau U (1 / d)) := by
    classical
    exact Measurable.ite hU measurable_const measurable_const
  exact measurable_decay hG hU hp

variable [IsProbabilityMeasure μ] {q : ℝ}

private theorem firstLayer_memLp (hG : R.IsGraph G) (hd : 2 ≤ d) (hU : MeasurableSet U) :
    MemLp (firstLayerTest G U d) 2 μ := by
  refine MemLp.of_bound (measurable_firstLayer hG hU).aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
  obtain ⟨h0, h1, _⟩ := firstLayer_bounds (G := G) (U := U) hd x
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h1

/-- Only the initial set can contribute positively to the energy. -/
theorem integral_firstLayer_le (hG : R.IsGraph G) (hd : 2 ≤ d) (hreg : ∀ x, deg G x = d)
    (hU : MeasurableSet U) :
    ∫ x, lap G (firstLayerTest G U d) x * firstLayerTest G U d x ∂μ ≤
      (1 - 1 / (d : ℝ)) * (cut μ G U Uᶜ).toReal := by
  let F := firstLayerTest G U d
  have hm : Measurable F := measurable_firstLayer hG hU
  have hb : ∀ x, |F x| ≤ 1 := fun x => by
    obtain ⟨h0, h1, _⟩ := firstLayer_bounds (G := G) (U := U) hd x
    exact (abs_of_nonneg h0).le.trans h1
  have hL : MemLp (lap G F) 2 μ :=
    MemLp.of_bound (measurable_lap hG hm).aestronglyMeasurable (d * (2 * 1))
      (Eventually.of_forall (abs_lap_le hG.finite hreg hb))
  have htotal : Integrable (fun x => lap G F x * F x) μ := hL.integrable_mul (firstLayer_memLp hG hd hU)
  have hout : ∀ y ∉ U, plateau U (1 / d) y = 1 * (1 / d) := by
    intro y hy
    rw [plateau, ite_eq_right hy, one_mul]
  have hinside : ∫ x in U, lap G F x * F x ∂μ = (1 - 1 / (d : ℝ)) * (cut μ G U Uᶜ).toReal := by
    have hpoint : ∀ x ∈ U, lap G F x * F x =
        (1 - 1 / (d : ℝ)) * ((G.neighborSet x ∩ Uᶜ).encard : ℝ≥0∞).toReal := by
      intro x hx
      unfold F firstLayerTest
      rw [lap_decay_of_mem hG.finite hout le_rfl hx, decay_of_mem hx, lap_plateau hG.finite hx]
    rw [setIntegral_congr_fun hU hpoint, integral_const_mul, integral_toReal, cut]
    · exact (measurable_cut_fun hG hU.compl).aemeasurable
    · refine Eventually.of_forall fun x => ?_
      rw [← ((hG.finite x).subset inter_subset_left).cast_ncard_eq]
      exact ENNReal.natCast_lt_top _
  have hrest : ∫ x in Uᶜ, lap G F x * F x ∂μ ≤ 0 := by
    refine setIntegral_nonpos hU.compl fun x hx => ?_
    by_cases hw : x ∈ layer G U 1
    · exact mul_nonpos_of_nonpos_of_nonneg (lap_firstLayer_le_zero hG.finite hd hreg hw)
        (firstLayer_bounds hd x).1
    · rw [show F x = 0 from firstLayer_out hx hw, mul_zero]
  rw [← integral_add_compl hU htotal, hinside]
  exact add_le_of_nonpos_right hrest

/-- Centering the first-layer test lowers its squared norm by at most ((1 + q) μ(U))².
The energy is unchanged. -/
theorem firstLayer_centered_le (hG : R.IsGraph G) (hd : 2 ≤ d) (hreg : ∀ x, deg G x = d)
    (hU : MeasurableSet U) (hcut : (cut μ G U Uᶜ).toReal ≤ q * μ.real U) :
    lowest μ G * (μ.real U - ((1 + q) * μ.real U) ^ 2) ≤ q * (1 - 1 / (d : ℝ)) * μ.real U := by
  let F := firstLayerTest G U d
  have hFL : MemLp F 2 μ := firstLayer_memLp hG hd hU
  have hFi : Integrable F μ := hFL.integrable one_le_two
  set m := ∫ x, F x ∂μ with hm
  -- The mean is bounded by the total measure of the two layers.
  have hm0 : 0 ≤ m := integral_nonneg fun x => (firstLayer_bounds hd x).1
  have hmB : m ≤ (1 + q) * μ.real U := by
    have hW : MeasurableSet (layer G U 1) := measurableSet_layer hG hU
    have htop : cut μ G U Uᶜ ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) (measure_ne_top μ U))
        (cut_le hG (fun x => (hreg x).le) hU.compl)
    have hsize : μ.real (layer G U 1) ≤ q * μ.real U :=
      (ENNReal.toReal_mono htop (measure_layer_one hG hU)).trans hcut
    have hi : Integrable (U.indicator (1 : X → ℝ)) μ := (integrable_const _).indicator hU
    have hj : Integrable ((layer G U 1).indicator (1 : X → ℝ)) μ := (integrable_const _).indicator hW
    refine (integral_mono hFi (hi.add hj) (fun x => (firstLayer_bounds hd x).2.2)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add hi hj, integral_indicator_one hU, integral_indicator_one hW, add_mul, one_mul]
    exact add_le_add le_rfl hsize
  -- The initial set contributes its full mass to the squared norm.
  have hnorm : μ.real U ≤ ∫ x, F x ^ 2 ∂μ := by
    rw [← integral_indicator_one hU]
    refine integral_mono ((integrable_const _).indicator hU) hFL.integrable_sq fun x => ?_
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, show F x = 1 from firstLayer_mem hx, one_pow]
      exact le_rfl
    · rw [indicator_of_notMem hx]
      exact sq_nonneg _
  have hgap := spectralGap_lowest hG hreg (fun x => F x - m) (hFL.sub (memLp_const m)) (by
    rw [integral_sub hFi (integrable_const _), integral_const, probReal_univ, one_smul, sub_self])
  have hvar : ∫ x, (F x - m) ^ 2 ∂μ = (∫ x, F x ^ 2 ∂μ) - m ^ 2 := by
    have he : ∀ x, (F x - m) ^ 2 = F x ^ 2 + (-(2 * m) * F x + m ^ 2) := fun x => by ring
    have hi : Integrable (fun x => -(2 * m) * F x + m ^ 2) μ := (hFi.const_mul _).add (integrable_const _)
    rw [integral_congr_ae (Eventually.of_forall he), integral_add hFL.integrable_sq hi,
      integral_add (hFi.const_mul _) (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul, ← hm]
    ring
  rw [lap_inner_sub_const hG hreg hFL m, hvar] at hgap
  have hvar' := sub_le_sub hnorm (pow_le_pow_left₀ hm0 hmB 2)
  refine (mul_le_mul_of_nonneg_left hvar' (lowest_nonneg hG hreg)).trans (hgap.trans ?_)
  refine (integral_firstLayer_le hG hd hreg hU).trans ?_
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have ht : 1 / (d : ℝ) ≤ 1 := (div_le_one (by linarith)).2 hd'
  rw [mul_comm q, mul_assoc]
  exact mul_le_mul_of_nonneg_left hcut (sub_nonneg.2 ht)

/-- **Section 9.1, the first-layer bound.** Apply the centered estimate to arbitrarily
small sets of positive measure whose outgoing cut is bounded by q times their mass. -/
theorem lowest_le_firstLayer (hG : R.IsGraph G) (hd : 2 ≤ d) (hreg : ∀ x, deg G x = d)
    (H : ∀ ε > 0, ∃ U, MeasurableSet U ∧ 0 < μ.real U ∧ μ.real U ≤ ε ∧
      (cut μ G U Uᶜ).toReal ≤ q * μ.real U) :
    lowest μ G ≤ q * (1 - 1 / (d : ℝ)) := by
  by_contra! hlt
  have h0 := lowest_nonneg hG hreg
  have hpos : 0 < lowest μ G * (1 + q) ^ 2 + 1 := by positivity
  obtain ⟨U, hU, hu, huε, hcut⟩ :=
    H ((lowest μ G - q * (1 - 1 / (d : ℝ))) / (lowest μ G * (1 + q) ^ 2 + 1))
      (div_pos (sub_pos.2 hlt) hpos)
  have h1 := firstLayer_centered_le hG hd hreg hU hcut
  have h2 := mul_le_mul_of_nonneg_right ((le_div_iff₀ hpos).1 huε) hu.le
  linarith only [h1, h2, sq_pos_of_pos hu]

end Paper10
