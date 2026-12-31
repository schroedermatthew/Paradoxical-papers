import Paper10.Layers
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Paper 10: decaying test functions (proof of Proposition 11)

The test function `decay` takes given values `h` on `U`, the value `v t ^ j` on the layer `j` for `1 ≤ j ≤ J`, and zero elsewhere.
`gap_le_of_test` is the limit argument: if suitable sets `U` of arbitrarily small measure exist, then the constant of a spectral gap is
at most `(1 - t) (d - 1 - 1 / t)`.
-/

namespace Paper10

open MeasureTheory Set Function Filter
open scoped ENNReal Topology

variable {X : Type*} {G : SimpleGraph X} {U : Set X} {x y : X} {j J d : ℕ} {h : X → ℝ} {v t : ℝ}

/-- The test function. -/
noncomputable def decay (G : SimpleGraph X) (U : Set X) (h : X → ℝ) (v t : ℝ) (J : ℕ) (x : X) : ℝ :=
  ∑ j ∈ Finset.range (J + 1), (layer G U j).indicator (fun x => if j = 0 then h x else v * t ^ j) x

theorem decay_of_layer (hx : x ∈ layer G U j) (hj : j ≤ J) : decay G U h v t J x = if j = 0 then h x else v * t ^ j := by
  rw [decay, Finset.sum_eq_single j, indicator_of_mem hx]
  · exact fun i _ hij => indicator_of_notMem (fun hi => hij (layer_unique hi hx)) _
  · exact fun h => absurd (Finset.mem_range.2 (by omega)) h

theorem decay_of_mem (hx : x ∈ U) : decay G U h v t J x = h x := decay_of_layer (j := 0) hx (Nat.zero_le J)

theorem decay_of_succ (hx : x ∈ layer G U (j + 1)) (hj : j + 1 ≤ J) : decay G U h v t J x = v * t ^ (j + 1) := by
  rw [decay_of_layer hx hj]; exact ite_eq_right (Nat.succ_ne_zero j)

theorem decay_of_notMem (hx : ∀ j ≤ J, x ∉ layer G U j) : decay G U h v t J x = 0 :=
  Finset.sum_eq_zero fun j hj => indicator_of_notMem (hx j (by have := Finset.mem_range.1 hj; omega)) _

/-- One inward neighbor contributes at most `a`, and each other neighbor at most `b`. -/
theorem lap_le_of_inward {f : X → ℝ} (hfin : ∀ x, (G.neighborSet x).Finite) (hreg : ∀ x, deg G x = d) (e : G.Adj x y) {a b : ℝ}
    (ha : f x - f y ≤ a) (hb : ∀ z, G.Adj x z → f x - f z ≤ b) : lap G f x ≤ a + (d - 1) * b := by
  classical
  have h1 : ∑' z : G.neighborSet x, (f x - f z) = ∑ z ∈ (hfin x).toFinset, (f x - f z) := by
    conv_lhs => rw [← (hfin x).coe_toFinset]
    exact Finset.tsum_subtype' _ fun z => f x - f z
  have hy : y ∈ (hfin x).toFinset := (hfin x).mem_toFinset.2 e
  have hcard : ((hfin x).toFinset.erase y).card = d - 1 := by
    rw [Finset.card_erase_of_mem hy, ← ncard_eq_toFinset_card _ (hfin x)]; exact congrArg (· - 1) (hreg x)
  have hd : 1 ≤ d := by
    rw [← hreg x]; exact (ncard_pos (hfin x)).2 ⟨y, e⟩
  rw [lap_eq hfin, h1, ← Finset.add_sum_erase _ _ hy]
  refine add_le_add ha ?_
  have h2 := Finset.sum_le_card_nsmul ((hfin x).toFinset.erase y) (fun z => f x - f z) b
    fun z hz => hb z ((hfin x).mem_toFinset.1 (Finset.mem_of_mem_erase hz))
  rw [hcard, nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one] at h2
  exact h2

section Pointwise

variable (hfin : ∀ x, (G.neighborSet x).Finite) (hreg : ∀ x, deg G x = d) (hv : 0 < v) (ht : 0 < t) (ht1 : t < 1)
  (hU0 : ∀ x ∈ U, v ≤ h x) (hout : ∀ x ∉ U, h x = v * t) (hbd : ∀ x ∈ U, ∀ y ∉ U, G.Adj x y → h x = v)

include hv ht hU0 in
theorem decay_nonneg (x : X) : 0 ≤ decay G U h v t J x := by
  refine Finset.sum_nonneg fun j _ => indicator_nonneg (fun x hx => ?_) x
  by_cases hj : j = 0
  · subst hj; rw [ite_eq_left rfl]; exact hv.le.trans (hU0 x hx)
  · rw [ite_eq_right hj]; positivity

include hfin hout in
/-- On `U` the Laplacian of the test function is the Laplacian of `h`. -/
theorem lap_decay_of_mem (hJ : 1 ≤ J) (hx : x ∈ U) : lap G (decay G U h v t J) x = lap G h x := by
  rw [lap_eq hfin, lap_eq hfin]
  refine tsum_congr fun ⟨y, hy⟩ => ?_
  rw [decay_of_mem hx]
  by_cases hyU : y ∈ U
  · rw [decay_of_mem hyU]
  · rw [decay_of_succ (j := 0) ⟨.inr ⟨x, hx, hy.symm⟩, hyU⟩ hJ, hout y hyU, zero_add, pow_one]

include hfin hreg hv ht ht1 hU0 hbd in
/-- The estimate on the layers. The last layer has an extra term. -/
theorem lap_decay_of_layer (hj : j + 1 ≤ J) (hx : x ∈ layer G U (j + 1)) :
    lap G (decay G U h v t J) x ≤ (1 - t) * (d - 1 - 1 / t) * (v * t ^ (j + 1)) + if j + 1 = J then (d - 1) * (v * t ^ (J + 1)) else 0 := by
  obtain ⟨y, hy, e⟩ := exists_inward hx
  have hxU : x ∉ U := fun h => by have := layer_unique (j := 0) hx h; omega
  -- the value at the inward neighbor
  have h1 : decay G U h v t J y = v * t ^ j := by
    cases j with
    | zero =>
      have hy' : y ∈ U := hy
      rw [decay_of_mem hy', hbd y hy' x hxU e.symm, pow_zero, mul_one]
    | succ j => exact decay_of_succ hy (by omega)
  have h2 := decay_of_succ (h := h) (v := v) (t := t) hx hj
  have hd : 1 ≤ (d : ℝ) := by
    have : 1 ≤ d := by rw [← hreg x]; exact (ncard_pos (hfin x)).2 ⟨y, e⟩
    exact_mod_cast this
  have ha : decay G U h v t J x - decay G U h v t J y ≤ v * t ^ (j + 1) - v * t ^ j := by rw [h1, h2]
  have h3 : v * t ^ (j + 1) - v * t ^ j = v * t ^ (j + 1) * (1 - 1 / t) := by
    rw [pow_succ]; field_simp
  by_cases hJ : j + 1 = J
  · rw [ite_eq_left hJ]
    have hb : ∀ z, G.Adj x z → decay G U h v t J x - decay G U h v t J z ≤ v * t ^ (j + 1) := fun z _ => by
      rw [h2]; linarith [decay_nonneg (J := J) (G := G) hv ht hU0 z]
    refine (lap_le_of_inward hfin hreg e ha hb).trans (le_of_eq ?_)
    rw [h3, ← hJ, pow_succ t (j + 1)]; field_simp; ring
  · rw [ite_eq_right hJ, add_zero]
    have hb : ∀ z, G.Adj x z → decay G U h v t J x - decay G U h v t J z ≤ v * t ^ (j + 1) - v * t ^ (j + 2) := fun z ez => by
      rw [h2]
      have h4 : v * t ^ (j + 2) ≤ decay G U h v t J z := by
        obtain ⟨i, hi, hz⟩ := exists_layer (near_of_adj (layer_subset hx) ez)
        have h5 : v * t ^ (j + 2) ≤ v * t ^ i := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht1.le hi) hv.le
        cases i with
        | zero =>
          have hz' : z ∈ U := hz
          rw [decay_of_mem hz']
          rw [pow_zero, mul_one] at h5
          exact h5.trans (hU0 z hz')
        | succ i => rw [decay_of_succ hz (by omega)]; exact h5
      linarith
    refine (lap_le_of_inward hfin hreg e ha hb).trans (le_of_eq ?_)
    rw [h3, show j + 2 = j + 1 + 1 from rfl, pow_succ t (j + 1)]; field_simp; ring

include hfin hreg hv ht ht1 hU0 hout hbd in
/-- The pointwise estimate for `F Δ F`. -/
theorem decay_mul_lap_le (hJ : 1 ≤ J) (x : X) : lap G (decay G U h v t J) x * decay G U h v t J x ≤
    (1 - t) * (d - 1 - 1 / t) * decay G U h v t J x ^ 2 +
      U.indicator (fun x => lap G h x * h x - (1 - t) * (d - 1 - 1 / t) * h x ^ 2) x +
      (layer G U J).indicator (fun _ => (d - 1) * v ^ 2 * t ^ (2 * J + 1)) x := by
  by_cases h1 : ∃ j ≤ J, x ∈ layer G U j
  · obtain ⟨j, hj, hx⟩ := h1
    cases j with
    | zero =>
      have hxU : x ∈ U := hx
      rw [indicator_of_mem hxU, lap_decay_of_mem hfin hout hJ hxU, decay_of_mem hxU,
        indicator_of_notMem fun h => by have := layer_unique hx h; omega]
      linarith
    | succ j =>
      have hxU : x ∉ U := fun h => by have := layer_unique (j := 0) hx h; omega
      have h2 := lap_decay_of_layer hfin hreg hv ht ht1 hU0 hbd hj hx
      have h3 : 0 ≤ v * t ^ (j + 1) := by positivity
      rw [indicator_of_notMem hxU, add_zero, decay_of_succ hx hj]
      have h4 := mul_le_mul_of_nonneg_right h2 h3
      refine h4.trans (le_of_eq ?_)
      by_cases hJ' : j + 1 = J
      · subst hJ'
        rw [ite_eq_left rfl, indicator_of_mem hx]; ring
      · rw [ite_eq_right hJ', indicator_of_notMem fun h => hJ' (layer_unique hx h)]; ring
  · push Not at h1
    rw [decay_of_notMem h1, indicator_of_notMem (h1 J le_rfl), indicator_of_notMem (show x ∉ U from h1 0 (Nat.zero_le J))]
    simp

end Pointwise

variable [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} [MeasurableEq X] {c₀ C : ℝ}

theorem measurable_decay (hG : R.IsGraph G) (hU : MeasurableSet U) (hh : Measurable h) : Measurable (decay G U h v t J) := by
  refine Finset.measurable_fun_sum _ fun j _ => Measurable.indicator ?_ (measurableSet_layer hG hU)
  by_cases hj : j = 0
  · simp only [hj, ite_true]; exact hh
  · simp only [hj, ite_false]; exact measurable_const

theorem measurable_lap (hG : R.IsGraph G) {f : X → ℝ} (hf : Measurable f) : Measurable (lap G f) := by
  have h1 : lap G f = fun x => (deg G x : ℝ) * f x - ∫ y, f y ∂nbKernel hG x := funext fun x => by rw [integral_nb, lap]
  rw [h1]
  exact (((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp (measurable_deg hG)).mul hf).sub
    hf.stronglyMeasurable.integral_kernel.measurable

theorem abs_lap_le (hfin : ∀ x, (G.neighborSet x).Finite) (hreg : ∀ x, deg G x = d) {f : X → ℝ} {b : ℝ} (hf : ∀ x, |f x| ≤ b) (x : X) :
    |lap G f x| ≤ d * (2 * b) := by
  classical
  have h1 : ∑' z : G.neighborSet x, (f x - f z) = ∑ z ∈ (hfin x).toFinset, (f x - f z) := by
    conv_lhs => rw [← (hfin x).coe_toFinset]
    exact Finset.tsum_subtype' _ fun z => f x - f z
  rw [lap_eq hfin, h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (2 * b) fun z _ => ?_).trans (le_of_eq ?_))
  · refine (abs_sub _ _).trans ?_
    linarith [hf x, hf z]
  · rw [← ncard_eq_toFinset_card _ (hfin x), nsmul_eq_mul]
    congr 1; exact_mod_cast hreg x

/-- The integral of `F Δ F` is at most `λ ‖F‖²` plus the error from the last layer. -/
theorem integral_decay_le [IsProbabilityMeasure μ] (hG : R.IsGraph G) (hreg : ∀ x, deg G x = d) (hv : 0 < v) (hv1 : v ≤ 1) (ht : 0 < t)
    (ht1 : t < 1) (hU : MeasurableSet U) (hh : Measurable h) (hU0 : ∀ x ∈ U, v ≤ h x ∧ h x ≤ 1) (hout : ∀ x ∉ U, h x = v * t)
    (hbd : ∀ x ∈ U, ∀ y ∉ U, G.Adj x y → h x = v)
    (hint : ∫ x in U, lap G h x * h x ∂μ ≤ (1 - t) * (d - 1 - 1 / t) * ∫ x in U, h x ^ 2 ∂μ) (hJ : 1 ≤ J) :
    ∫ x, lap G (decay G U h v t J) x * decay G U h v t J x ∂μ ≤ (1 - t) * (d - 1 - 1 / t) * ∫ x, decay G U h v t J x ^ 2 ∂μ +
      (d - 1) * v ^ 2 * t ^ (2 * J + 1) * μ.real (layer G U J) := by
  have hb : ∀ x, |decay G U h v t J x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (decay_nonneg hv ht (fun x hx => (hU0 x hx).1) x)]
    by_cases h1 : ∃ j ≤ J, x ∈ layer G U j
    · obtain ⟨j, hj, hx⟩ := h1
      cases j with
      | zero => rw [decay_of_mem (U := U) hx]; exact (hU0 x hx).2
      | succ j => rw [decay_of_succ hx hj]; exact (mul_le_of_le_one_right hv.le (pow_le_one₀ ht.le ht1.le)).trans hv1
    · push Not at h1; rw [decay_of_notMem h1]; exact zero_le_one
  have hb' : ∀ x, |h x| ≤ 1 := fun x => by
    by_cases hx : x ∈ U
    · rw [abs_of_nonneg (hv.le.trans (hU0 x hx).1)]; exact (hU0 x hx).2
    · rw [hout x hx, abs_of_nonneg (by positivity)]; exact (mul_le_of_le_one_right hv.le ht1.le).trans hv1
  have hFm := measurable_decay (v := v) (t := t) (J := J) hG hU hh
  have hsq : ∀ {f : X → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) → Integrable (fun x => f x ^ 2) μ := fun hf h1 =>
    (MemLp.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall h1)).integrable_sq
  have hlap : ∀ {f : X → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) → Integrable (fun x => lap G f x * f x) μ := fun {f} hf h1 => by
    have h2 : MemLp (lap G f) 2 μ := MemLp.of_bound (measurable_lap hG hf).aestronglyMeasurable (d * (2 * 1))
      (Eventually.of_forall (abs_lap_le hG.finite hreg h1))
    have h3 : MemLp f 2 μ := MemLp.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall h1)
    exact h2.integrable_mul h3
  have hI1 : Integrable (fun x => (1 - t) * (d - 1 - 1 / t) * decay G U h v t J x ^ 2) μ := (hsq hFm hb).const_mul _
  have hI2 : Integrable (fun x => lap G h x * h x - (1 - t) * (d - 1 - 1 / t) * h x ^ 2) μ := (hlap hh hb').sub ((hsq hh hb').const_mul _)
  have hI3 : Integrable ((layer G U J).indicator fun _ => (d - 1) * v ^ 2 * t ^ (2 * J + 1)) μ :=
    (integrable_const _).indicator (measurableSet_layer hG hU)
  have h1 := integral_mono (hlap hFm hb) ((hI1.add (hI2.indicator hU)).add hI3)
    fun x => decay_mul_lap_le hG.finite hreg hv ht ht1 (fun x hx => (hU0 x hx).1) hout hbd hJ x
  refine h1.trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (f := fun x => _ + _) (hI1.add (hI2.indicator hU)) hI3, integral_add hI1 (hI2.indicator hU), integral_const_mul,
    integral_indicator hU, integral_indicator (measurableSet_layer hG hU), setIntegral_const, smul_eq_mul,
    integral_sub (hlap hh hb').integrableOn ((hsq hh hb').const_mul _).integrableOn, integral_const_mul]
  linarith

end Paper10
