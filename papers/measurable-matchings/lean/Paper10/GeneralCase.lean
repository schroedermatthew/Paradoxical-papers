import Paper10.SmallUnions

/-!
# Paper 10: the test function of the general case (proof of Proposition 11)

Suppose that the odd components of `G - A` with `s` vertices and `g` outgoing edges have positive measure, and let `q ≥ g / s`. The test
function that is one on a small union of these components and decays by the factor `t = 1 / (d - 1 - q)` through the layers shows that
the infimum `m₀` is at most `q (1 - t)`.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} {G : SimpleGraph X} {A U : Set X} {d s g : ℕ} {t q : ℝ}

open Classical in
/-- The function that is one on `U` and `t` elsewhere. -/
noncomputable def plateau (U : Set X) (t : ℝ) (x : X) : ℝ := if x ∈ U then 1 else t

/-- On `U` the Laplacian of this function counts the neighbors outside `U`. -/
theorem lap_plateau (hfin : ∀ x, (G.neighborSet x).Finite) {x : X} (hx : x ∈ U) :
    lap G (plateau U t) x * plateau U t x = (1 - t) * ((G.neighborSet x ∩ Uᶜ).encard : ℝ≥0∞).toReal := by
  classical
  have h1 : ∑' z : G.neighborSet x, (plateau U t x - plateau U t z) = ∑ z ∈ (hfin x).toFinset, (plateau U t x - plateau U t z) := by
    conv_lhs => rw [← (hfin x).coe_toFinset]
    exact Finset.tsum_subtype' _ fun z => plateau U t x - plateau U t z
  have h2 : ∀ z ∈ (hfin x).toFinset, plateau U t x - plateau U t z = if z ∈ Uᶜ then 1 - t else 0 := fun z _ => by
    by_cases hz : z ∈ U
    · rw [ite_eq_right (show z ∉ Uᶜ from not_not.2 hz), plateau, plateau, ite_eq_left hx, ite_eq_left hz, sub_self]
    · rw [ite_eq_left (show z ∈ Uᶜ from hz), plateau, plateau, ite_eq_left hx, ite_eq_right hz]
  have h3 : G.neighborSet x ∩ Uᶜ = ((hfin x).toFinset.filter (· ∈ Uᶜ) : Finset X) := by ext y; simp
  rw [lap_eq hfin, h1, Finset.sum_congr rfl h2, ← Finset.sum_filter, Finset.sum_const, h3, encard_coe_eq_coe_finsetCard, plateau,
    ite_eq_left hx, nsmul_eq_mul, mul_one, mul_comm]
  rfl

variable [MeasurableEq X]

/-- The function `plateau U t` satisfies the conditions of the limit argument. -/
theorem isTest_plateau [IsProbabilityMeasure μ] (hG : R.IsGraph G) (hU : MeasurableSet U) (ht1 : t < 1)
    (htq : (d : ℝ) - 1 - 1 / t = q) (hcut : (cut μ G U Uᶜ).toReal ≤ q * μ.real U) : IsTest μ G d 1 t q U (plateau U t) where
  measurableSet := hU
  measurable := by classical exact Measurable.ite hU measurable_const measurable_const
  bounds x hx := by rw [plateau, ite_eq_left hx]; exact ⟨le_rfl, le_rfl⟩
  outside x hx := by rw [plateau, ite_eq_right hx, one_mul]
  boundary x hx _ _ _ := by rw [plateau, ite_eq_left hx]
  cut_le := hcut
  integral_le := by
    have h1 : ∫ x in U, lap G (plateau U t) x * plateau U t x ∂μ = (1 - t) * (cut μ G U Uᶜ).toReal := by
      rw [setIntegral_congr_fun hU fun x hx => lap_plateau hG.finite hx, integral_const_mul, integral_toReal, cut]
      · exact (measurable_cut_fun hG hU.compl).aemeasurable
      · refine Filter.Eventually.of_forall fun x => ?_
        rw [← ((hG.finite x).subset inter_subset_left).cast_ncard_eq]; exact ENNReal.natCast_lt_top _
    have h2 : ∫ x in U, plateau U t x ^ 2 ∂μ = μ.real U := by
      rw [setIntegral_congr_fun hU (g := fun _ => (1 : ℝ)) fun x hx => by simp only [plateau, ite_eq_left hx, one_pow], setIntegral_const,
        smul_eq_mul, mul_one]
    rw [h1, h2, htq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hcut (by linarith)

omit [MeasurableEq X] in
/-- **The general case.** The factor by which the test function decays is `t = 1 / (d - 1 - q)`. -/
theorem lowest_le_of_type [StandardBorelSpace X] [IsProbabilityMeasure μ] (hG : R.IsGraph G) (hd : 1 ≤ d) (hreg : ∀ x, deg G x = d)
    (h0 : ∀ x, μ {x} = 0) (hA : MeasurableSet A) (hs : 0 < s) (hpos : 0 < μ.real (⋃₀ oddType G A s g)) (hgs : (g : ℝ) / s ≤ q)
    (hq1 : 1 < (d : ℝ) - 1 - q) (hq2 : (d : ℝ) - 1 < (d - 1 - q) ^ 2) : lowest μ G ≤ q * (1 - 1 / (d - 1 - q)) := by
  obtain ⟨φ, hφ⟩ := exists_measurableEmbedding_real X
  have hq0 : 0 ≤ q := le_trans (by positivity) hgs
  set t := 1 / ((d : ℝ) - 1 - q) with ht
  have ht0 : 0 < t := one_div_pos.2 (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith)).2 hq1
  have htq : (d : ℝ) - 1 - 1 / t = q := by rw [ht, one_div_one_div]; ring
  have h1 := gap_le_of_test (v := 1) (t := t) (C := q) hG hd hreg (lowest_nonneg hG hreg) (spectralGap_lowest hG hreg) one_pos le_rfl
    ht0 ht1 hq0 ?_ ?_
  · rw [htq] at h1; linarith
  · rw [ht, div_pow, one_pow, mul_one_div, div_lt_one (by positivity)]; exact hq2
  · intro ε hε
    have hfam : R.IsFam (oddType G A s g) :=
      isFam_of_subset hG hA (oddType_subset.trans oddComps_subset) (measurableSet_oddType hG hA)
    obtain ⟨𝒥, h2, h3, h4, h5⟩ := hfam.exists_small hφ.injective hφ.measurable h0 hpos hε
    refine ⟨⋃₀ 𝒥, plateau (⋃₀ 𝒥) t, isTest_plateau hG h3.measurableSet_sUnion ht1 htq ?_, h4, h5⟩
    exact (cut_sUnion_le hG hφ.injective hφ.measurable h3 h2 hs).trans (mul_le_mul_of_nonneg_right hgs measureReal_nonneg)

end Paper10
