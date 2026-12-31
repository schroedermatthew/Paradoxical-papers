import Paper10.Decay

/-!
# Paper 10: the limit argument for the spectral condition (proof of Proposition 11)

`IsTest` lists what the proof of Proposition 11 needs of a set `U` and of the values `h` of the test function on `U`. If there are such
sets of arbitrarily small positive measure, then the constant of a spectral gap is at most `(1 - t) (d - 1 - 1 / t)` (`gap_le_of_test`).
-/

namespace Paper10

open MeasureTheory Set Function Filter
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} {G : SimpleGraph X} {U : Set X} {d : ℕ} {h : X → ℝ}
  {v t c₀ C : ℝ}

/-- The values `h` lie between `v` and `1` on `U`, they are `v` at the points of `U` that have a neighbor outside `U`, and `v t` outside
`U`. The edge measure of the cut between `U` and its complement is at most `C μ(U)`, and the integral of `h Δ h` over `U` is at most
`λ` times that of `h ^ 2`. -/
structure IsTest (μ : Measure X) (G : SimpleGraph X) (d : ℕ) (v t C : ℝ) (U : Set X) (h : X → ℝ) : Prop where
  measurableSet : MeasurableSet U
  measurable : Measurable h
  bounds : ∀ x ∈ U, v ≤ h x ∧ h x ≤ 1
  outside : ∀ x ∉ U, h x = v * t
  boundary : ∀ x ∈ U, ∀ y ∉ U, G.Adj x y → h x = v
  cut_le : (cut μ G U Uᶜ).toReal ≤ C * μ.real U
  integral_le : ∫ x in U, lap G h x * h x ∂μ ≤ (1 - t) * (d - 1 - 1 / t) * ∫ x in U, h x ^ 2 ∂μ

variable [MeasurableEq X] [IsProbabilityMeasure μ]

theorem IsTest.measure_layer (hT : IsTest μ G d v t C U h) (hG : R.IsGraph G) (hd : 1 ≤ d) (hreg : ∀ x, deg G x = d) (j : ℕ) :
    μ.real (layer G U (j + 1)) ≤ ((d : ℝ) - 1) ^ j * (C * μ.real U) := by
  have h1 := measure_layer_le hG hT.measurableSet hreg j
  have h2 : cut μ G U Uᶜ ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) (measure_ne_top μ U)) ?_
    rw [cut, ← setLIntegral_const]
    refine lintegral_mono fun x => ?_
    rw [← hreg x, ← encard_eq_deg hG]
    exact ENat.toENNReal_le.2 (encard_le_encard inter_subset_left)
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) h2) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, Nat.cast_sub hd, Nat.cast_one] at h3
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  exact h3.trans (mul_le_mul_of_nonneg_left hT.cut_le (pow_nonneg (by linarith) j))

/-- **The limit argument.** First the measure of `U` tends to zero with a fixed number `J` of layers, and then `J` tends to infinity. -/
theorem gap_le_of_test (hG : R.IsGraph G) (hd : 1 ≤ d) (hreg : ∀ x, deg G x = d) (hc₀ : 0 ≤ c₀) (hgap : SpectralGap μ G c₀) (hv : 0 < v)
    (hv1 : v ≤ 1) (ht : 0 < t) (ht1 : t < 1) (hC : 0 ≤ C) (hρ : (d - 1) * t ^ 2 < 1)
    (H : ∀ ε > 0, ∃ U h, IsTest μ G d v t C U h ∧ 0 < μ.real U ∧ μ.real U ≤ ε) : c₀ ≤ (1 - t) * (d - 1 - 1 / t) := by
  by_contra! hlt
  set lam := (1 - t) * ((d : ℝ) - 1 - 1 / t) with hlam
  have hd' : (0 : ℝ) ≤ d - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set δ := (c₀ - lam) * v ^ 2 with hδ
  have hδ0 : 0 < δ := mul_pos (by linarith) (by positivity)
  -- the number of layers
  obtain ⟨n, hn⟩ : ∃ n : ℕ, v ^ 2 * C * t * ((d - 1) * t ^ 2) ^ (n + 1) < δ / 3 := by
    have h1 : Tendsto (fun n : ℕ => v ^ 2 * C * t * (((d : ℝ) - 1) * t ^ 2) ^ (n + 1)) atTop (𝓝 (v ^ 2 * C * t * 0)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hρ).comp (tendsto_add_atTop_nat 1)).const_mul _
    rw [mul_zero] at h1
    exact (h1.eventually_lt_const (show 0 < δ / 3 by positivity)).exists
  set J := n + 1 with hJ
  -- the measure of `U`
  set B := 1 + ∑ j ∈ Finset.range J, ((d : ℝ) - 1) ^ j * C with hB
  have hB0 : 0 ≤ B := add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => by positivity)
  obtain ⟨U, h, hT, hu, huε⟩ := H (δ / (3 * (c₀ * B ^ 2 + 1))) (by positivity)
  set u := μ.real U with hudef
  have hU := hT.measurableSet
  have hU0 : ∀ x ∈ U, v ≤ h x := fun x hx => (hT.bounds x hx).1
  set F := decay G U h v t J with hF
  have hFm : Measurable F := measurable_decay hG hU hT.measurable
  have hF0 : ∀ x, 0 ≤ F x := decay_nonneg hv ht hU0
  -- the values of `F` are at most one near `U` and zero elsewhere
  have hFle : ∀ x, F x ≤ ∑ j ∈ Finset.range (J + 1), (layer G U j).indicator 1 x := fun x => by
    refine Finset.sum_le_sum fun j _ => indicator_le_indicator' fun hx => ?_
    by_cases hj : j = 0
    · subst hj; rw [ite_eq_left rfl]; exact (hT.bounds x hx).2
    · rw [ite_eq_right hj]; exact (mul_le_of_le_one_right hv.le (pow_le_one₀ ht.le ht1.le)).trans hv1
  have hF1 : ∀ x, F x ≤ 1 := fun x => by
    by_cases h1 : ∃ j ≤ J, x ∈ layer G U j
    · obtain ⟨j, hj, hx⟩ := h1
      refine (hFle x).trans (le_of_eq ?_)
      rw [Finset.sum_eq_single j, indicator_of_mem hx]
      · rfl
      · exact fun i _ hij => indicator_of_notMem (fun hi => hij (layer_unique hi hx)) _
      · exact fun h => absurd (Finset.mem_range.2 (by omega)) h
    · push Not at h1; rw [hF, decay_of_notMem h1]; exact zero_le_one
  have hFL : MemLp F 2 μ := MemLp.of_bound hFm.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hF0 x)]; exact hF1 x)
  -- the integral of `F`
  set m := ∫ x, F x ∂μ with hm
  have hm0 : 0 ≤ m := integral_nonneg hF0
  have hmB : m ≤ B * u := by
    have h1 : ∀ j, Integrable ((layer G U j).indicator (1 : X → ℝ)) μ := fun j =>
      (integrable_const (1 : ℝ)).indicator (measurableSet_layer hG hU)
    refine (integral_mono (hFL.integrable (by norm_num)) (integrable_finsetSum _ fun j _ => h1 j) hFle).trans ?_
    rw [integral_finsetSum _ fun j _ => h1 j, Finset.sum_congr rfl fun j _ => integral_indicator_one (measurableSet_layer hG hU),
      Finset.sum_range_succ', hB, add_mul, one_mul, add_comm, Finset.sum_mul]
    refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
    rw [mul_assoc]; exact hT.measure_layer hG hd hreg j
  -- the square of the norm of `F`
  have hF2 : v ^ 2 * u ≤ ∫ x, F x ^ 2 ∂μ := by
    have h1 : ∫ x, U.indicator (fun _ => v ^ 2) x ∂μ = v ^ 2 * u := by
      rw [integral_indicator hU, setIntegral_const, smul_eq_mul, mul_comm]
    rw [← h1]
    refine integral_mono ((integrable_const _).indicator hU) hFL.integrable_sq fun x => ?_
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, hF, decay_of_mem hx]; exact pow_le_pow_left₀ hv.le (hU0 x hx) 2
    · rw [indicator_of_notMem hx]; exact sq_nonneg _
  -- the spectral gap for `F` minus its mean
  have h1 := hgap (fun x => F x - m) (hFL.sub (memLp_const m)) (by
    rw [integral_sub (hFL.integrable (by norm_num)) (integrable_const _), integral_const, probReal_univ, one_smul, sub_self])
  rw [lap_inner_sub_const hG hreg hFL m] at h1
  have h2 : ∫ x, (F x - m) ^ 2 ∂μ = ∫ x, F x ^ 2 ∂μ - m ^ 2 := by
    have h3 : ∀ x, (F x - m) ^ 2 = F x ^ 2 + (-(2 * m) * F x + m ^ 2) := fun x => by ring
    have hFi : Integrable F μ := hFL.integrable (by norm_num)
    have h4 : Integrable (fun x => -(2 * m) * F x + m ^ 2) μ := (hFi.const_mul _).add (integrable_const _)
    rw [integral_congr_ae (Eventually.of_forall h3), integral_add hFL.integrable_sq h4,
      integral_add (hFi.const_mul _) (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul, ← hm]
    ring
  rw [h2] at h1
  have h3 := integral_decay_le (v := v) (t := t) (J := J) hG hreg hv hv1 ht ht1 hU hT.measurable hT.bounds hT.outside hT.boundary
    hT.integral_le (by omega)
  -- the error from the last layer
  have h4 : (d - 1) * v ^ 2 * t ^ (2 * J + 1) * μ.real (layer G U J) ≤ δ / 3 * u := by
    have h5 := hT.measure_layer hG hd hreg n
    calc (d - 1) * v ^ 2 * t ^ (2 * J + 1) * μ.real (layer G U J)
        ≤ (d - 1) * v ^ 2 * t ^ (2 * J + 1) * (((d : ℝ) - 1) ^ n * (C * u)) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = v ^ 2 * C * t * ((d - 1) * t ^ 2) ^ (n + 1) * u := by rw [hJ, mul_pow, ← pow_mul]; ring
      _ ≤ δ / 3 * u := mul_le_mul_of_nonneg_right hn.le hu.le
  -- the error from the mean
  have h5 : c₀ * m ^ 2 ≤ δ / 3 * u := by
    have h6 : m ^ 2 ≤ (B * u) ^ 2 := pow_le_pow_left₀ hm0 hmB 2
    have h7 : (c₀ * B ^ 2 + 1) * u ≤ δ / 3 := by
      have h8 := mul_le_mul_of_nonneg_left huε (show 0 ≤ c₀ * B ^ 2 + 1 by positivity)
      refine h8.trans (le_of_eq ?_)
      field_simp
    calc c₀ * m ^ 2 ≤ c₀ * (B * u) ^ 2 := mul_le_mul_of_nonneg_left h6 hc₀
      _ ≤ (c₀ * B ^ 2 + 1) * u * u := by nlinarith [mul_pos hu hu]
      _ ≤ δ / 3 * u := mul_le_mul_of_nonneg_right h7 hu.le
  have h6 : δ * u ≤ (c₀ - lam) * ∫ x, F x ^ 2 ∂μ := by
    rw [hδ, mul_assoc]; exact mul_le_mul_of_nonneg_left hF2 (by linarith)
  have h7 : 0 < δ * u := mul_pos hδ0 hu
  linarith

end Paper10
