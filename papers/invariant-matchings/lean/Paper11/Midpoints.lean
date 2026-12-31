import Paper11.FlatLaws
import Paper11.Layouts

/-!
# Paper 11: the law of the midpoints (Section 11.3)

The law of the midpoints of `M` equal intervals is a finite law with `M` atoms of equal mass. So a mixture of its translates is a finite law too.
-/

namespace Paper11

open Set Function MeasureTheory
open scoped ENNReal

/-- The `i`-th midpoint of the `M` equal parts of `[0, N]`. -/
noncomputable def mid (N : ℝ) (M : ℕ) (i : Fin M) : ℝ := ((i.1 : ℝ) + 1 / 2) * (N / M)

theorem mids_apply {N : ℝ} (hN : 0 < N) {M : ℕ} (hM : 0 < M) {s : Set ℝ} (hs : MeasurableSet s) :
    mids N M s = ∑ i : Fin M, ENNReal.ofReal (1 / M) * Measure.dirac (mid N M i) s := by
  classical
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : 0 < N / M := div_pos hN hM'
  let I : Fin M → Set ℝ := fun i => Ioc ((i.1 : ℝ) * (N / M)) (((i.1 : ℝ) + 1) * (N / M))
  have hI : ∀ i, MeasurableSet (I i) := fun i => measurableSet_Ioc
  -- on each interval the midpoint is constant
  have h2 : ∀ i, ∀ x ∈ I i, midpt N M x = mid N M i := fun i x hx => by
    have h3 : ⌈x * (M / N)⌉ = (i.1 : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]
      have h4 : x * (M / N) = x / (N / M) := by field_simp
      rw [h4]
      constructor
      · have h5 := (lt_div_iff₀ h1).2 hx.1
        push_cast; linarith
      · have h5 := (div_le_iff₀ h1).2 hx.2
        push_cast; linarith
    rw [midpt, h3, mid]
    push_cast; ring
  have hd : Pairwise (Disjoint on I) := fun i j hij => by
    refine disjoint_left.2 fun x hx hx' => hij ?_
    have h3 : midpt N M x = midpt N M x := rfl
    rw [h2 i x hx] at h3
    have h4 : mid N M i = mid N M j := by rw [← h2 i x hx, ← h2 j x hx']
    have h5 := mul_right_cancel₀ h1.ne' h4
    exact Fin.ext (by exact_mod_cast add_right_cancel h5)
  have hu : ⋃ i, I i = Ioc 0 N := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) h1.le) hi.1, hi.2.trans ?_⟩
      have h3 : ((i.1 : ℝ) + 1) ≤ M := by exact_mod_cast i.2
      calc ((i.1 : ℝ) + 1) * (N / M) ≤ M * (N / M) := mul_le_mul_of_nonneg_right h3 h1.le
        _ = N := by field_simp
    · rintro ⟨h3, h4⟩
      have h5 : 0 < x / (N / M) := div_pos h3 h1
      have h6 : x / (N / M) ≤ M := by rw [div_le_iff₀ h1]; calc x ≤ N := h4
                                        _ = M * (N / M) := by field_simp
      have h7 : 0 < ⌈x / (N / M)⌉₊ := Nat.ceil_pos.2 h5
      have h8 : ⌈x / (N / M)⌉₊ ≤ M := Nat.ceil_le.2 h6
      refine ⟨⟨⌈x / (N / M)⌉₊ - 1, by omega⟩, ?_, ?_⟩
      · rw [← lt_div_iff₀ h1]
        have h9 := Nat.ceil_lt_add_one h5.le
        change ((⌈x / (N / M)⌉₊ - 1 : ℕ) : ℝ) < _
        rw [Nat.cast_sub h7, Nat.cast_one]; linarith
      · rw [← div_le_iff₀ h1]
        have h9 := Nat.le_ceil (x / (N / M))
        change _ ≤ ((⌈x / (N / M)⌉₊ - 1 : ℕ) : ℝ) + 1
        rw [Nat.cast_sub h7, Nat.cast_one]; linarith
  have h3 : ∀ i, volume (midpt N M ⁻¹' s ∩ I i) = ENNReal.ofReal (N / M) * Measure.dirac (mid N M i) s := fun i => by
    rw [Measure.dirac_apply' _ hs]
    by_cases h : mid N M i ∈ s
    · have h4 : midpt N M ⁻¹' s ∩ I i = I i := inter_eq_right.2 fun x hx => by change midpt N M x ∈ s; rw [h2 i x hx]; exact h
      rw [h4, indicator_of_mem h, Real.volume_Ioc, Pi.one_apply, mul_one]
      congr 1; ring
    · have h4 : midpt N M ⁻¹' s ∩ I i = ∅ := eq_empty_of_forall_notMem fun x hx => h (by have h5 : midpt N M x ∈ s := hx.1; rwa [h2 i x hx.2] at h5)
      rw [h4, indicator_of_notMem h, measure_empty, mul_zero]
  have h4 : volume (midpt N M ⁻¹' s ∩ Ioc 0 N) = ∑ i, volume (midpt N M ⁻¹' s ∩ I i) := by
    rw [← hu, inter_iUnion, measure_iUnion (fun i j hij => (hd hij).mono inter_subset_right inter_subset_right) fun i => ((measurable_midpt N M) hs).inter (hI i), tsum_fintype]
  rw [mids, Measure.map_apply (measurable_midpt N M) hs, unif, smul_apply, Measure.restrict_apply ((measurable_midpt N M) hs), h4, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h3, ← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_inv_of_pos hN, ← ENNReal.ofReal_mul (inv_nonneg.2 hN.le)]
  congr 1
  field_simp

/-- **A mixture of translates of the midpoint law** is a finite law. -/
theorem mix_mids {ι : Type*} [Fintype ι] {w σ : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {N : ℝ} (hN : 0 < N) {M : ℕ} (hM : 0 < M) :
    mix w σ (mids N M) = law (fun v : ι × Fin M => w v.1 / M) fun v => mid N M v.2 + σ v.1 := by
  refine Measure.ext fun s hs => ?_
  rw [mix, law, sum_apply, sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm : Measurable fun x : ℝ => x + σ i := measurable_id.add_const _
  rw [smul_apply, Measure.map_apply hm hs, mids_apply hN hM (hm hs), smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (hm hs), ← mul_assoc, ← ENNReal.ofReal_mul (hw i), mul_one_div]
  rfl

end Paper11
