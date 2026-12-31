import Paper10.LemmaTwo
import Paper10.Moment
import Paper10.PropSeven

/-!
# Paper 10: Theorem A(a) (Section 7.2)

The path bound of Proposition 8 and the summation of Section 7.2 show that the condition of Lemma 2 holds for `r_i = 2 ^ (i - 1)`.
-/

namespace Paper10

open MeasureTheory Set Function Filter
open scoped ENNReal Topology

/-- The dyadic numbers `2⁻ᴶ` up to `t ≤ 1` have at least the sum `t`. -/
theorem le_tsum_dyadic {t : ℝ≥0∞} (ht : t ≤ 1) : t ≤ ∑' J : ℕ, if (2⁻¹ : ℝ≥0∞) ^ J ≤ t then 2⁻¹ ^ J else 0 := by
  classical
  rcases eq_or_ne t 0 with rfl | h0
  · exact zero_le
  have hex : ∃ J : ℕ, (2⁻¹ : ℝ≥0∞) ^ J ≤ t := by
    have h1 : Tendsto (fun J : ℕ => (2⁻¹ : ℝ≥0∞) ^ J) atTop (𝓝 0) := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.one_half_lt_one
    exact ((h1.eventually_lt_const (pos_iff_ne_zero.2 h0)).exists).imp fun _ h => h.le
  set K := Nat.find hex with hK
  have hKt : (2⁻¹ : ℝ≥0∞) ^ K ≤ t := Nat.find_spec hex
  -- the largest dyadic number up to `t` is larger than `t / 2`
  have h1 : t ≤ 2 * 2⁻¹ ^ K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h, pow_zero, mul_one]; exact ht.trans one_le_two
    · have h2 := Nat.find_min hex (Nat.sub_one_lt (by omega) : K - 1 < K)
      rw [not_le] at h2
      refine h2.le.trans (le_of_eq ?_)
      conv_rhs => rw [← Nat.sub_add_cancel h, pow_succ, mul_comm, mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  have h2 : ∑' r : ℕ, (2⁻¹ : ℝ≥0∞) ^ (K + r) = 2 * 2⁻¹ ^ K := by
    simp only [pow_add]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, mul_comm]
  rw [← h2] at h1
  refine h1.trans (le_trans (le_of_eq (tsum_congr fun r => ?_)) (tsum_comp_le_tsum_of_injective (add_right_injective K) _))
  refine (ite_eq_left (le_trans ?_ hKt)).symm
  exact pow_le_pow_right_of_le_one ENNReal.one_half_lt_one.le (Nat.le_add_right K r)

/-- The powers `2 ^ i` with `2 ^ i ≤ B` that belong to a set of indices have at most the sum `2B`. -/
theorem tsum_pow_le {S : ℕ → Prop} [DecidablePred S] {B : ℝ≥0∞} (hS : ∀ i, S i → 2 ^ i ≤ B) :
    (∑' i : ℕ, if S i then (2 : ℝ≥0∞) ^ i else 0) ≤ 2 * B := by
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    split_ifs with h
    · calc (∑ i ∈ Finset.range n, if S i then (2 : ℝ≥0∞) ^ i else 0) + 2 ^ n ≤ ∑ i ∈ Finset.range n, (2 : ℝ≥0∞) ^ i + 2 ^ n := by
            gcongr with i; split_ifs <;> simp
        _ ≤ 2 ^ n + 2 ^ n := by
            gcongr
            have h1 : ∑ i ∈ Finset.range n, (2 : ℕ) ^ i ≤ 2 ^ n := by
              rw [Nat.geomSum_eq le_rfl]; simp
            exact_mod_cast h1
        _ = 2 * 2 ^ n := (two_mul _).symm
        _ ≤ 2 * B := by gcongr; exact hS n h
    · rw [add_zero]; exact ih

/-- Summation in the opposite order. -/
theorem sum_swap_ne_top {U : ℕ → ℝ≥0∞} (hU : ∀ i, U i ≤ 1) {B : ℕ → ℝ≥0∞} (hB : ∑' J, 2⁻¹ ^ J * B J ≠ ∞)
    (h : ∀ i J, 2⁻¹ ^ J ≤ U i → 2 ^ i ≤ 1 + B J) : ∑' i, 2 ^ i * U i ≠ ∞ := by
  classical
  have h1 : ∑' i, 2 ^ i * U i ≤ ∑' J, 2⁻¹ ^ J * (2 * (1 + B J)) := by
    calc ∑' i, 2 ^ i * U i ≤ ∑' i, 2 ^ i * ∑' J : ℕ, if (2⁻¹ : ℝ≥0∞) ^ J ≤ U i then 2⁻¹ ^ J else 0 :=
          tsum_le_tsum fun i => by gcongr; exact le_tsum_dyadic (hU i)
      _ = ∑' i, ∑' J : ℕ, 2⁻¹ ^ J * if (2⁻¹ : ℝ≥0∞) ^ J ≤ U i then 2 ^ i else 0 := by
          refine tsum_congr fun i => ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun J => ?_
          split_ifs
          · rw [mul_comm]
          · rw [mul_zero, mul_zero]
      _ = ∑' J : ℕ, ∑' i, 2⁻¹ ^ J * if (2⁻¹ : ℝ≥0∞) ^ J ≤ U i then 2 ^ i else 0 := tsum_comm
      _ ≤ _ := tsum_le_tsum fun J => by
          rw [ENNReal.tsum_mul_left]
          gcongr
          exact tsum_pow_le fun i hi => h i J hi
  refine ne_top_of_le_ne_top ?_ h1
  have h2 : ∑' J : ℕ, (2⁻¹ : ℝ≥0∞) ^ J * (2 * (1 + B J)) = 2 * 2 + 2 * ∑' J, 2⁻¹ ^ J * B J := by
    have h3 : ∀ J : ℕ, (2⁻¹ : ℝ≥0∞) ^ J * (2 * (1 + B J)) = 2 * 2⁻¹ ^ J + 2 * (2⁻¹ ^ J * B J) := fun J => by ring
    rw [tsum_congr h3, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
  rw [h2]
  exact ENNReal.add_ne_top.2 ⟨by finiteness, ENNReal.mul_ne_top ENNReal.ofNat_ne_top hB⟩

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {G : SimpleGraph X} {h : ℕ → PartialEquiv X X}

/-- The moments of the degree and of `f = 1 + deg`. -/
theorem lintegral_cost_cube_ne_top [IsFiniteMeasure μ] (h3 : ∫⁻ x, (deg G x : ℝ≥0∞) ^ 3 ∂μ ≠ ∞) :
    ∫⁻ x, (cost G x : ℝ≥0∞) ^ (3 : ℝ) ∂μ ≠ ∞ := by
  have h1 : ∀ x, (cost G x : ℝ≥0∞) ^ (3 : ℝ) ≤ 4 + 4 * (deg G x : ℝ≥0∞) ^ 3 := fun x => by
    have h2 : ∀ d : ℕ, (1 + d) ^ 3 ≤ 4 + 4 * d ^ 3 := fun d => by
      have : ((1 + d) ^ 3 : ℤ) ≤ 4 + 4 * d ^ 3 := by nlinarith [mul_nonneg (sq_nonneg ((d : ℤ) - 1)) (by positivity : (0 : ℤ) ≤ d + 1)]
      exact_mod_cast this
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
    exact_mod_cast h2 (deg G x)
  refine ne_top_of_le_ne_top ?_ (lintegral_mono h1)
  rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  exact ENNReal.add_ne_top.2 ⟨by finiteness, ENNReal.mul_ne_top ENNReal.ofNat_ne_top h3⟩

theorem lintegral_deg_ne_top (h3 : ∫⁻ x, (deg G x : ℝ≥0∞) ^ 3 ∂μ ≠ ∞) : ∫⁻ x, (deg G x : ℝ≥0∞) ∂μ ≠ ∞ := by
  refine ne_top_of_le_ne_top h3 (lintegral_mono fun x => ?_)
  have h2 : deg G x ≤ deg G x ^ 3 := Nat.le_self_pow (by norm_num) _
  exact_mod_cast h2

theorem ofReal_avg {f : X → ℕ} [IsFiniteMeasure μ] (hf : Measurable f) (hint : ∫⁻ x, (f x : ℝ≥0∞) ∂μ ≠ ∞) (j : ℕ) :
    ENNReal.ofReal (avg μ f j) = avgE μ f j := by
  rw [avg, avgE, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal ((lintegral_fstar_le hf _).trans_lt (lt_top_iff_ne_top.2 hint)).ne,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

/-- The sum of the numbers `2⁻ᴶ L_J` is finite. -/
theorem sum_pathBound_ne_top [MeasurableEq X] {R : MPRel μ} [IsFiniteMeasure μ] (hG : R.IsGraph G)
    (h3 : ∫⁻ x, (deg G x : ℝ≥0∞) ^ 3 ∂μ ≠ ∞) (c c₀ : ℝ) : ∑' J, 2⁻¹ ^ J * ENNReal.ofReal (pathBound μ G c c₀ J) ≠ ∞ := by
  have hint := lintegral_cost_ne_top (lintegral_deg_ne_top h3)
  have hf := measurable_cost hG
  have h1 := sum_cost_ne_top hf (lintegral_cost_cube_ne_top h3) (shift c)
  have h2 : ∀ J, 2⁻¹ ^ J * ENNReal.ofReal (pathBound μ G c c₀ J) ≤ ENNReal.ofReal (constThree c c₀) * (2⁻¹ ^ J *
      ((∑ j ∈ Finset.range (J + shift c + 1), avgE μ (cost G) j) * ∑ j ∈ Finset.range (J + shift c + 1), avgE μ (cost G) j ^ 2)) := by
    intro J
    have h0 : ∀ j, 0 ≤ avg μ (cost G) j := avg_nonneg
    have hP : ENNReal.ofReal (sumP μ G c J) = ∑ j ∈ Finset.range (J + shift c + 1), avgE μ (cost G) j := by
      rw [sumP, ENNReal.ofReal_sum_of_nonneg fun j _ => h0 j]
      exact Finset.sum_congr rfl fun j _ => ofReal_avg hf hint j
    have hR : ENNReal.ofReal (sumR μ G c J) = ∑ j ∈ Finset.range (J + shift c + 1), avgE μ (cost G) j ^ 2 := by
      rw [sumR, ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
      exact Finset.sum_congr rfl fun j _ => by rw [ENNReal.ofReal_pow (h0 j), ofReal_avg hf hint j]
    have hP0 : 0 ≤ sumP μ G c J := Finset.sum_nonneg fun j _ => h0 j
    have hR0 : 0 ≤ sumR μ G c J := Finset.sum_nonneg fun j _ => by positivity
    rw [pathBound, mul_assoc, ENNReal.ofReal_mul' (mul_nonneg hP0 hR0), ENNReal.ofReal_mul hP0, hP, hR]
    exact le_of_eq (by ring)
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum h2)
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1

/-- **Theorem A(a) (measurable perfect matchings).** Let `G` be a locally finite graph that is given by countably many Borel
isomorphisms `h i` between Borel subsets that preserve `μ`. If `G` satisfies edge expansion (1) with a constant `c₀ > 0`, the degree has
a finite third moment, and (2) holds with a constant `c < 1`, then `G` has a Borel matching that covers almost every vertex. -/
theorem theoremA_a [StandardBorelSpace X] [IsProbabilityMeasure μ] (hG : IsGivenBy G μ h) (hfin : ∀ x, (G.neighborSet x).Finite)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (h1 : Expands μ G c₀) (h3 : ∫⁻ x, (deg G x : ℝ≥0∞) ^ 3 ∂μ ≠ ∞) {c : ℝ} (hc : c < 1)
    (h2 : StrictTutte μ G c) : ∃ m : X → X, IsMatching G m ∧ Measurable m ∧ ∀ᵐ x ∂μ, m x ≠ x := by
  -- we may assume that `c` is not negative
  wlog hc0 : 0 ≤ c generalizing c
  · exact this (c := 0) zero_lt_one (fun A hA => (h2 A hA).trans (mul_le_mul_of_nonneg_right (not_le.1 hc0).le measureReal_nonneg)) le_rfl
  have hint := lintegral_deg_ne_top h3
  obtain ⟨M, hM1, hM0, hM2, hM3⟩ := lemma2 hG hfin (fun i => 2 ^ (i - 1)) fun i _ => Nat.one_le_two_pow
  obtain ⟨m, hm, hmm, -, hcov⟩ := hM3 (by
    have hsum := sum_swap_ne_top (U := fun i => μ {v | M i v = v}) (fun i => prob_le_one) (sum_pathBound_ne_top (hG.isGraph hfin) h3 c c₀)
      (fun i J hJ => ?_)
    · refine ne_of_eq_of_ne (tsum_congr fun i => ?_) hsum
      rw [Nat.add_sub_cancel]; push_cast; rfl
    · -- if `u_i ≥ 2⁻ᴶ`, then the length limit at the stage `i` is smaller than `L_J`
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [pow_zero]; exact le_self_add
      obtain ⟨Z, hZ, hno⟩ := (hM2 i hi).2
      have hJ' : (2 ^ J : ℝ)⁻¹ ≤ μ.real {v | M i v = v} := by
        rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (by finiteness), ofReal_half_pow]
        exact hJ
      obtain ⟨p, a, hp, ha, hpZ⟩ := proposition8 hG hfin hint hc₀ h1 hc0 hc h2 (hM1 i).1 (hM1 i).2 hJ' hZ
      have h4 : 2 ^ i ≤ a := by
        by_contra h5
        obtain ⟨j, hj, h6⟩ := hno p a hp (by
          have : 2 * 2 ^ (i - 1) = 2 ^ i := by rw [← pow_succ', Nat.sub_add_cancel hi]
          omega)
        exact hpZ j hj h6
      have h5 : (2 ^ i : ℝ) ≤ pathBound μ G c c₀ J := le_trans (by exact_mod_cast h4) ha
      calc (2 : ℝ≥0∞) ^ i = ENNReal.ofReal (2 ^ i) := by rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
        _ ≤ ENNReal.ofReal (pathBound μ G c c₀ J) := ENNReal.ofReal_le_ofReal h5
        _ ≤ _ := le_add_self)
  exact ⟨m, hm, hmm, hcov⟩

end Paper10
