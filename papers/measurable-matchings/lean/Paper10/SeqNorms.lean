import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Paper 10: norms of sequences (Section 7.2)

The `ℓ^p` norm of sequences with values in `[0, ∞]`, the triangle inequality for countable sums, and its application to sums of shifts.
-/

namespace Paper10

open MeasureTheory Set Function Filter
open scoped ENNReal Topology

/-- The `ℓ^p` norm of a sequence with values in `[0, ∞]`. -/
noncomputable def seqNorm (p : ℝ) (a : ℕ → ℝ≥0∞) : ℝ≥0∞ := (∑' j, a j ^ p) ^ (1 / p)

variable {p : ℝ} {a b : ℕ → ℝ≥0∞}

theorem seqNorm_add_le (hp : 1 ≤ p) (a b : ℕ → ℝ≥0∞) : seqNorm p (a + b) ≤ seqNorm p a + seqNorm p b := by
  have h := ENNReal.lintegral_Lp_add_le (μ := Measure.count) (f := a) (g := b) (measurable_of_countable a).aemeasurable
    (measurable_of_countable b).aemeasurable hp
  simp only [lintegral_count] at h
  exact h

theorem seqNorm_zero (hp : 0 < p) : seqNorm p 0 = 0 := by
  simp [seqNorm, hp]

theorem seqNorm_sum_le (hp : 1 ≤ p) (a : ℕ → ℕ → ℝ≥0∞) (n : ℕ) :
    seqNorm p (fun j => ∑ r ∈ Finset.range n, a r j) ≤ ∑ r ∈ Finset.range n, seqNorm p (a r) := by
  induction n with
  | zero => exact (seqNorm_zero (by linarith)).le
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : (fun j => ∑ r ∈ Finset.range (n + 1), a r j) = (fun j => ∑ r ∈ Finset.range n, a r j) + a n := by
      funext j; rw [Finset.sum_range_succ]; rfl
    rw [h1]
    exact (seqNorm_add_le hp _ _).trans (by gcongr)

/-- The triangle inequality for countable sums. -/
theorem seqNorm_tsum_le (hp : 1 ≤ p) (a : ℕ → ℕ → ℝ≥0∞) :
    seqNorm p (fun j => ∑' r, a r j) ≤ ∑' r, seqNorm p (a r) := by
  have hp0 : 0 < p := by linarith
  -- the powers of the partial sums increase to the power of the sum
  have h1 : ∀ j, (∑' r, a r j) ^ p = ⨆ n, (∑ r ∈ Finset.range n, a r j) ^ p := fun j => by
    rw [ENNReal.tsum_eq_iSup_nat]
    exact (ENNReal.orderIsoRpow p hp0).map_iSup _
  have h2 : ∑' j, (∑' r, a r j) ^ p = ⨆ n, ∑' j, (∑ r ∈ Finset.range n, a r j) ^ p := by
    have h4 := lintegral_iSup (μ := Measure.count) (f := fun n j => (∑ r ∈ Finset.range n, a r j) ^ p)
      (fun n => measurable_of_countable _) fun n n' hn j =>
        ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hn)) hp0.le
    simp only [lintegral_count] at h4
    rw [tsum_congr h1, h4]
  rw [seqNorm, h2]
  have h3 : (⨆ n, ∑' j, (∑ r ∈ Finset.range n, a r j) ^ p) ^ (1 / p) = ⨆ n, (∑' j, (∑ r ∈ Finset.range n, a r j) ^ p) ^ (1 / p) :=
    (ENNReal.orderIsoRpow (1 / p) (by positivity)).map_iSup _
  rw [h3]
  exact iSup_le fun n => (seqNorm_sum_le hp a n).trans (sum_le_tsum _)

theorem seqNorm_mul_left (hp : 0 < p) (c : ℝ≥0∞) (a : ℕ → ℝ≥0∞) : seqNorm p (fun j => c * a j) = c * seqNorm p a := by
  rw [seqNorm, seqNorm]
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne',
    ENNReal.rpow_one]

theorem seqNorm_mono (hp : 0 < p) (h : ∀ j, a j ≤ b j) : seqNorm p a ≤ seqNorm p b :=
  ENNReal.rpow_le_rpow (tsum_le_tsum fun j => ENNReal.rpow_le_rpow (h j) hp.le) (by positivity)

/-- A shift does not increase the norm. -/
theorem seqNorm_shift_le (hp : 0 < p) (r : ℕ) (a : ℕ → ℝ≥0∞) : seqNorm p (fun j => a (j + r)) ≤ seqNorm p a :=
  ENNReal.rpow_le_rpow (tsum_comp_le_tsum_of_injective (add_left_injective r) fun j => a j ^ p) (by positivity)

theorem seqNorm_ne_top_iff (hp : 0 < p) : seqNorm p a ≠ ∞ ↔ ∑' j, a j ^ p ≠ ∞ := by
  rw [seqNorm, Ne, ENNReal.rpow_eq_top_iff_of_pos (by positivity)]

/-- A sum of shifts with summable weights has a finite norm. -/
theorem seqNorm_shifts_ne_top (hp : 1 ≤ p) {w : ℕ → ℝ≥0∞} (hw : ∑' r, w r ≠ ∞) (ha : seqNorm p a ≠ ∞) :
    seqNorm p (fun j => ∑' r, w r * a (j + r)) ≠ ∞ := by
  have hp0 : 0 < p := by linarith
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hw ha) ((seqNorm_tsum_le hp fun r j => w r * a (j + r)).trans ?_)
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun r => ?_
  rw [seqNorm_mul_left hp0]
  gcongr
  exact seqNorm_shift_le hp0 r a

/-- A shift to the right, with zeros at the places without a preimage, does not increase a sum. -/
theorem tsum_shift_right_le (g : ℕ → ℝ≥0∞) (b s : ℕ) : (∑' J, if s ≤ J + b then g (J + b - s) else 0) ≤ ∑' j, g j := by
  have h1 : (∑' J, if s ≤ J + b then g (J + b - s) else 0) = ∑' J : {J | s ≤ J + b}, g (J + b - s) := by
    rw [tsum_subtype {J | s ≤ J + b} fun J => g (J + b - s)]
    refine tsum_congr fun J => ?_
    rw [indicator_apply]
    rfl
  rw [h1]
  refine tsum_comp_le_tsum_of_injective (f := fun J : {J | s ≤ J + b} => (J : ℕ) + b - s) ?_ g
  rintro ⟨J, hJ⟩ ⟨J', hJ'⟩ h
  have h2 : s ≤ J + b := hJ
  have h3 : s ≤ J' + b := hJ'
  have h4 : J + b - s = J' + b - s := h
  exact Subtype.ext (by change J = J'; omega)

theorem half_rpow_lt_one (hp : 0 < p) : (2⁻¹ : ℝ≥0∞) ^ (1 / p) < 1 :=
  ENNReal.rpow_lt_one ENNReal.one_half_lt_one (by positivity)

theorem tsum_half_rpow_ne_top (hp : 0 < p) : ∑' r : ℕ, ((2⁻¹ : ℝ≥0∞) ^ (1 / p)) ^ r ≠ ∞ := by
  rw [ENNReal.tsum_geometric, Ne, ENNReal.inv_eq_top, tsub_eq_zero_iff_le, not_le]
  exact half_rpow_lt_one hp

theorem half_rpow_pow_rpow (hp : 0 < p) (j : ℕ) : (((2⁻¹ : ℝ≥0∞) ^ (1 / p)) ^ j) ^ p = 2⁻¹ ^ j := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show 1 / p * (j * p) = (j : ℝ) by field_simp,
    ENNReal.rpow_natCast]

/-- If the sum of the numbers `2⁻ʲ a_j ^ p` is finite, then so is the sum of the numbers `2⁻ᴶ (a_0 + ⋯ + a_{J+b}) ^ p`. -/
theorem partial_sums_ne_top (hp : 1 ≤ p) (b : ℕ) {a : ℕ → ℝ≥0∞} (h : ∑' j, 2⁻¹ ^ j * a j ^ p ≠ ∞) :
    ∑' J, 2⁻¹ ^ J * (∑ j ∈ Finset.range (J + b + 1), a j) ^ p ≠ ∞ := by
  have hp0 : 0 < p := by linarith
  set w : ℝ≥0∞ := 2⁻¹ ^ (1 / p) with hw
  have hw0 : w ≠ 0 := by rw [hw]; simp
  have hwt : w ≠ ∞ := (half_rpow_lt_one hp0).ne_top
  -- the sequence `z` and its shifts
  set z : ℕ → ℝ≥0∞ := fun j => w ^ j * a j with hz
  have hz1 : seqNorm p z ≠ ∞ := by
    rw [seqNorm_ne_top_iff hp0]
    refine ne_of_eq_of_ne (tsum_congr fun j => ?_) h
    rw [hz, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, half_rpow_pow_rpow hp0]
  let Z : ℕ → ℕ → ℝ≥0∞ := fun s J => if s ≤ J + b then z (J + b - s) else 0
  have hZ : ∀ s, seqNorm p (Z s) ≤ seqNorm p z := fun s => by
    refine ENNReal.rpow_le_rpow (le_trans (le_of_eq (tsum_congr fun J => ?_)) (tsum_shift_right_le (fun j => z j ^ p) b s)) (by positivity)
    simp only [Z]
    split_ifs
    · rfl
    · exact ENNReal.zero_rpow_of_pos hp0
  have h1 : ∀ J, w ^ b * (w ^ J * ∑ j ∈ Finset.range (J + b + 1), a j) = ∑' s, w ^ s * Z s J := by
    intro J
    rw [tsum_eq_sum (s := Finset.range (J + b + 1))]
    · rw [← mul_assoc, ← pow_add, Finset.mul_sum, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun s hs => ?_
      have h2 : s ≤ J + b := by have := Finset.mem_range.1 hs; omega
      simp only [Z, hz, ite_eq_left h2]
      rw [← mul_assoc, ← pow_add, show J + b + 1 - 1 - s = J + b - s by omega, show s + (J + b - s) = b + J by omega]
    · intro s hs
      have h2 : ¬s ≤ J + b := fun h => hs (Finset.mem_range.2 (by omega))
      simp only [Z, ite_eq_right h2, mul_zero]
  have h2 : seqNorm p (fun J => w ^ b * (w ^ J * ∑ j ∈ Finset.range (J + b + 1), a j)) ≠ ∞ := by
    rw [show (fun J => w ^ b * (w ^ J * ∑ j ∈ Finset.range (J + b + 1), a j)) = fun J => ∑' s, w ^ s * Z s J from funext h1]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (tsum_half_rpow_ne_top hp0) hz1) ((seqNorm_tsum_le hp fun s J => w ^ s * Z s J).trans ?_)
    rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun s => ?_
    rw [seqNorm_mul_left hp0]
    gcongr
    exact hZ s
  rw [seqNorm_mul_left hp0] at h2
  have h3 : seqNorm p (fun J => w ^ J * ∑ j ∈ Finset.range (J + b + 1), a j) ≠ ∞ := fun h4 => h2 (by
    rw [h4]; exact ENNReal.mul_top (pow_ne_zero b hw0))
  rw [seqNorm_ne_top_iff hp0] at h3
  refine ne_of_eq_of_ne (tsum_congr fun J => ?_) h3
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, half_rpow_pow_rpow hp0]

/-- Hölder's inequality for sequences. -/
theorem tsum_mul_le {p q : ℝ} (hpq : p.HolderConjugate q) (a b : ℕ → ℝ≥0∞) : ∑' j, a j * b j ≤ seqNorm p a * seqNorm q b := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ := Measure.count) hpq (measurable_of_countable a).aemeasurable
    (measurable_of_countable b).aemeasurable
  simp only [lintegral_count] at h
  exact h

end Paper10
