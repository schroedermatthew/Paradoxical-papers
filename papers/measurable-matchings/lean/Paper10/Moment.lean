import Paper10.Rearrange
import Paper10.SeqNorms
import Mathlib.Tactic.FieldSimp

/-!
# Paper 10: summing the costs (Section 7.2)

If the third moment of `f` is finite, then the sum of the numbers `2⁻ʲ D_j³` is finite. This is formula (21). It follows that the sum
over all `J` of `2⁻ᴶ P_J R_J` is finite.
-/

namespace Paper10

open MeasureTheory Set Function Filter
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℕ}

/-- The number `D_j` as an extended real number. -/
noncomputable def avgE (μ : Measure X) (f : X → ℕ) (j : ℕ) : ℝ≥0∞ := 2 ^ j * ∫⁻ r in Ioc (0 : ℝ) (2 ^ j)⁻¹, fstar μ f r

theorem measurable_fstar : Measurable (fstar μ f) :=
  Measurable.tsum fun _ => measurable_const.indicator measurableSet_Ioc

variable [IsFiniteMeasure μ]

/-- The functions `f` and `f*` have the same third moment. -/
theorem lintegral_fstar_cube (hf : Measurable f) : ∫⁻ r, fstar μ f r ^ (3 : ℝ) = ∫⁻ x, (f x : ℝ≥0∞) ^ (3 : ℝ) ∂μ := by
  -- the intervals on which `f*` is constant are disjoint
  have h1 : ∀ r, fstar μ f r ^ (3 : ℝ) =
      ∑' a : ℕ, (Ioc (μ.real {x | a < f x}) (μ.real {x | a ≤ f x})).indicator (fun _ => (a : ℝ≥0∞) ^ (3 : ℝ)) r := by
    intro r
    by_cases h : ∃ a : ℕ, r ∈ Ioc (μ.real {x | a < f x}) (μ.real {x | a ≤ f x})
    · obtain ⟨a, ha⟩ := h
      have hne : ∀ b ≠ a, r ∉ Ioc (μ.real {x | b < f x}) (μ.real {x | b ≤ f x}) := by
        intro b hb hrb
        rcases lt_or_gt_of_ne hb with h2 | h2
        · have h3 : μ.real {x | a ≤ f x} ≤ μ.real {x | b < f x} := measureReal_mono fun x (hx : a ≤ f x) => lt_of_lt_of_le h2 hx
          linarith [ha.2, hrb.1]
        · have h3 : μ.real {x | b ≤ f x} ≤ μ.real {x | a < f x} := measureReal_mono fun x (hx : b ≤ f x) => lt_of_lt_of_le h2 hx
          linarith [hrb.2, ha.1]
      rw [fstar, tsum_eq_single a fun b hb => indicator_of_notMem (hne b hb) _,
        tsum_eq_single a fun b hb => indicator_of_notMem (hne b hb) _, indicator_of_mem ha, indicator_of_mem ha]
    · push Not at h
      rw [fstar, tsum_eq_zero_iff.2 fun a => indicator_of_notMem (h a) _, tsum_eq_zero_iff.2 fun a => indicator_of_notMem (h a) _]
      exact ENNReal.zero_rpow_of_pos (by norm_num)
  have h2 : ∀ x, (f x : ℝ≥0∞) ^ (3 : ℝ) = ∑' a : ℕ, {x | f x = a}.indicator (fun _ => (a : ℝ≥0∞) ^ (3 : ℝ)) x := by
    intro x
    rw [tsum_eq_single (f x) fun b hb => indicator_of_notMem (fun h : f x = b => hb h.symm) _, indicator_of_mem (by rfl)]
  have hm : ∀ a : ℕ, MeasurableSet {x | f x = a} := fun a => hf (measurableSet_singleton a)
  rw [lintegral_congr h1, lintegral_congr h2, lintegral_tsum fun a => (measurable_const.indicator measurableSet_Ioc).aemeasurable,
    lintegral_tsum fun a => (measurable_const.indicator (hm a)).aemeasurable]
  refine tsum_congr fun a => ?_
  rw [lintegral_indicator measurableSet_Ioc, lintegral_indicator (hm a), setLIntegral_const, setLIntegral_const, Real.volume_Ioc]
  congr 1
  have h3 : {x | f x = a} = {x | a ≤ f x} \ {x | a < f x} := by
    ext x
    change f x = a ↔ a ≤ f x ∧ ¬a < f x
    omega
  have h4 : {x | a < f x} ⊆ {x | a ≤ f x} := fun x (hx : a < f x) => hx.le
  rw [h3, ← measureReal_sdiff h4 (measurableSet_lt measurable_const hf), measureReal_def, ENNReal.ofReal_toReal (by finiteness)]

theorem ofReal_half_pow (i : ℕ) : ENNReal.ofReal (2 ^ i)⁻¹ = 2⁻¹ ^ i := by
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ENNReal.inv_pow]

/-- Every positive number up to `2⁻ʲ` lies in one of the dyadic intervals below `2⁻ʲ`. -/
theorem Ioc_eq_iUnion (j : ℕ) : Ioc (0 : ℝ) (2 ^ j)⁻¹ = ⋃ r, Ioc (2 ^ (j + r + 1) : ℝ)⁻¹ (2 ^ (j + r))⁻¹ := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨h0, h1⟩
    have hex : ∃ r : ℕ, (2 ^ (j + r + 1) : ℝ)⁻¹ < x := by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt x⁻¹ (by norm_num : (1 : ℝ) < 2)
      refine ⟨n, inv_lt_of_inv_lt₀ h0 (hn.trans_le (pow_le_pow_right₀ (by norm_num) (by omega)))⟩
    classical
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    by_cases h : Nat.find hex = 0
    · rw [h]; exact h1
    · have := Nat.find_min hex (Nat.sub_one_lt h)
      rw [not_lt, show j + (Nat.find hex - 1) + 1 = j + Nat.find hex by omega] at this
      exact this
  · rintro ⟨r, h1, h2⟩
    exact ⟨lt_trans (by positivity) h1, h2.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)))⟩

/-- **Formula (21).** If the third moment of `f` is finite, then the sum of the numbers `2⁻ʲ D_j³` is finite. -/
theorem formula21 (hf : Measurable f) (h3 : ∫⁻ x, (f x : ℝ≥0∞) ^ (3 : ℝ) ∂μ ≠ ∞) :
    ∑' j, 2⁻¹ ^ j * avgE μ f j ^ (3 : ℝ) ≠ ∞ := by
  set I : ℕ → Set ℝ := fun i => Ioc (2 ^ (i + 1))⁻¹ (2 ^ i)⁻¹ with hI
  set b : ℕ → ℝ≥0∞ := fun i => (∫⁻ r in I i, fstar μ f r ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) with hb
  set w : ℝ≥0∞ := 2⁻¹ ^ (1 / (3 : ℝ)) with hw
  have hw1 : w < 1 := half_rpow_lt_one (by norm_num)
  have hw3 : ∀ j, w ^ (3 * j) = 2⁻¹ ^ j := fun j => by
    rw [← half_rpow_pow_rpow (p := 3) (by norm_num) j, ← hw, mul_comm, pow_mul]
    exact (ENNReal.rpow_natCast _ 3).symm
  have hanti : Antitone fun i : ℕ => (2 ^ i : ℝ)⁻¹ := fun i j hij => inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hij)
  have hdisj : Pairwise (Disjoint on I) := by
    refine (pairwise_disjoint_on I).2 fun i j hij => ?_
    refine Set.disjoint_left.2 fun r h1 h2 => ?_
    have h4 : (2 ^ j : ℝ)⁻¹ ≤ (2 ^ (i + 1))⁻¹ := hanti hij
    linarith [h1.1, h2.2]
  -- the numbers `b_i` have a finite `ℓ³` norm
  have hbfin : seqNorm 3 b ≠ ∞ := by
    rw [seqNorm_ne_top_iff (by norm_num)]
    have h4 : ∀ i, b i ^ (3 : ℝ) = ∫⁻ r in I i, fstar μ f r ^ (3 : ℝ) := fun i => by
      rw [hb, ← ENNReal.rpow_mul]; norm_num
    rw [tsum_congr h4, ← lintegral_iUnion (fun i => measurableSet_Ioc) hdisj]
    exact ne_top_of_le_ne_top h3 ((setLIntegral_le_lintegral _ _).trans (lintegral_fstar_cube hf).le)
  -- Hölder's inequality on each interval
  have hhold : ∀ i, ∫⁻ r in I i, fstar μ f r ≤ w ^ (2 * i) * b i := by
    intro i
    have hpq : (3 : ℝ).HolderConjugate (3 / 2) := by rw [Real.holderConjugate_iff]; norm_num
    have h4 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (I i)) hpq (f := fstar μ f) (g := fun _ => 1)
      measurable_fstar.aemeasurable measurable_const.aemeasurable
    have h5 : ∫⁻ r in I i, (fun _ => (1 : ℝ≥0∞)) r ^ (3 / 2 : ℝ) ≤ 2⁻¹ ^ i := by
      simp only [ENNReal.one_rpow, setLIntegral_const, one_mul, hI, Real.volume_Ioc]
      rw [← ofReal_half_pow]
      exact ENNReal.ofReal_le_ofReal (sub_le_self _ (by positivity))
    have h6 : (2⁻¹ ^ i : ℝ≥0∞) ^ (1 / (3 / 2 : ℝ)) = w ^ (2 * i) := by
      rw [hw, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      congr 1; push_cast; ring
    calc ∫⁻ r in I i, fstar μ f r = ∫⁻ r in I i, (fstar μ f * (fun _ : ℝ => (1 : ℝ≥0∞))) r :=
          lintegral_congr fun r => (mul_one _).symm
      _ ≤ b i * (∫⁻ r in I i, (fun _ => (1 : ℝ≥0∞)) r ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)) := h4
      _ ≤ b i * (2⁻¹ ^ i) ^ (1 / (3 / 2 : ℝ)) := by gcongr
      _ = w ^ (2 * i) * b i := by rw [h6, mul_comm]
  -- the sum of shifts
  have hsum : ∀ j, w ^ j * avgE μ f j ≤ ∑' r, (w ^ 2) ^ r * b (j + r) := by
    intro j
    have h4 : ∫⁻ r in Ioc (0 : ℝ) (2 ^ j)⁻¹, fstar μ f r = ∑' r, ∫⁻ x in I (j + r), fstar μ f x := by
      rw [Ioc_eq_iUnion, lintegral_iUnion (fun r => measurableSet_Ioc) (hdisj.comp_of_injective (add_right_injective j))]
    have h5 : w ^ j * 2 ^ j * w ^ (2 * j) = 1 := by
      rw [mul_right_comm, ← pow_add, show j + 2 * j = 3 * j by omega, hw3, ← mul_pow,
        ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
    rw [avgE, h4, ← mul_assoc, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun r => ?_
    calc w ^ j * 2 ^ j * ∫⁻ x in I (j + r), fstar μ f x ≤ w ^ j * 2 ^ j * (w ^ (2 * (j + r)) * b (j + r)) := by
          gcongr; exact hhold _
      _ = w ^ j * 2 ^ j * w ^ (2 * j) * ((w ^ 2) ^ r * b (j + r)) := by rw [mul_add, pow_add, ← pow_mul]; ring
      _ = (w ^ 2) ^ r * b (j + r) := by rw [h5, one_mul]
  have h4 : seqNorm 3 (fun j => w ^ j * avgE μ f j) ≠ ∞ :=
    ne_top_of_le_ne_top (seqNorm_shifts_ne_top (by norm_num) (w := fun r => (w ^ 2) ^ r) (by
      rw [ENNReal.tsum_geometric, Ne, ENNReal.inv_eq_top, tsub_eq_zero_iff_le, not_le]
      exact pow_lt_one₀ zero_le hw1 two_ne_zero) hbfin) (seqNorm_mono (by norm_num) hsum)
  rw [seqNorm_ne_top_iff (by norm_num)] at h4
  refine ne_of_eq_of_ne (tsum_congr fun j => ?_) h4
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), half_rpow_pow_rpow (by norm_num)]

/-- The sum over all `J` of `2⁻ᴶ P_J R_J` is finite, where `P_J` and `R_J` are the sums of the numbers `D_j` and `D_j²` for
`j ≤ J + b`. -/
theorem sum_cost_ne_top (hf : Measurable f) (h3 : ∫⁻ x, (f x : ℝ≥0∞) ^ (3 : ℝ) ∂μ ≠ ∞) (b : ℕ) :
    ∑' J, 2⁻¹ ^ J * ((∑ j ∈ Finset.range (J + b + 1), avgE μ f j) * ∑ j ∈ Finset.range (J + b + 1), avgE μ f j ^ 2) ≠ ∞ := by
  have h21 := formula21 hf h3
  -- the exponents `3` and `3 / 2`
  have h1 := partial_sums_ne_top (p := 3) (by norm_num) b h21
  have h2 := partial_sums_ne_top (p := 3 / 2) (by norm_num) b (a := fun j => avgE μ f j ^ 2) (by
    refine ne_of_eq_of_ne (tsum_congr fun j => ?_) h21
    rw [← ENNReal.rpow_natCast (avgE μ f j) 2, ← ENNReal.rpow_mul]; norm_num)
  have hpq : (3 : ℝ).HolderConjugate (3 / 2) := by rw [Real.holderConjugate_iff]; norm_num
  set u : ℝ≥0∞ := 2⁻¹ ^ (1 / (3 : ℝ)) with hu
  set v : ℝ≥0∞ := 2⁻¹ ^ (1 / (3 / 2 : ℝ)) with hv
  have huv : u * v = 2⁻¹ := by
    rw [hu, hv, ← ENNReal.rpow_add _ _ (by simp) (by simp)]; norm_num
  have h4 := tsum_mul_le hpq (fun J => u ^ J * ∑ j ∈ Finset.range (J + b + 1), avgE μ f j)
    (fun J => v ^ J * ∑ j ∈ Finset.range (J + b + 1), avgE μ f j ^ 2)
  have h5 : seqNorm 3 (fun J => u ^ J * ∑ j ∈ Finset.range (J + b + 1), avgE μ f j) ≠ ∞ := by
    rw [seqNorm_ne_top_iff (by norm_num)]
    refine ne_of_eq_of_ne (tsum_congr fun J => ?_) h1
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), half_rpow_pow_rpow (by norm_num)]
  have h6 : seqNorm (3 / 2) (fun J => v ^ J * ∑ j ∈ Finset.range (J + b + 1), avgE μ f j ^ 2) ≠ ∞ := by
    rw [seqNorm_ne_top_iff (by norm_num)]
    refine ne_of_eq_of_ne (tsum_congr fun J => ?_) h2
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), half_rpow_pow_rpow (by norm_num)]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top h5 h6) (le_trans (le_of_eq (tsum_congr fun J => ?_)) h4)
  rw [← huv, mul_pow]; ring

end Paper10
