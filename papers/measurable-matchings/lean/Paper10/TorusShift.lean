import Paper10.Characters
import Paper10.Kesten

/-!
# Paper 10: the shift on a product of circles (Section 9)

A countable group `Γ` acts on `(ℝ / ℤ) ^ Γ` by shifts. The shift permutes the characters, and a nontrivial character has a finite stabilizer
(`finite_stabilizer`). So Kesten's estimate for `Γ` gives the same estimate for the square integrable functions with integral zero
(`shift_estimate`).
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal ComplexConjugate InnerProductSpace

section Parseval

variable {ι : Type*} [Countable ι]

/-- The coefficients of a real function with respect to the characters. -/
noncomputable def coef (f : (ι → UnitAddCircle) → ℝ) (n : ι →₀ ℤ) : ℂ := ∫ x, conj (chr n x) * (f x : ℂ) ∂torMeasure ι

theorem inner_chr {f : (ι → UnitAddCircle) → ℝ} (hf : MemLp (fun x => (f x : ℂ)) 2 (torMeasure ι)) (n : ι →₀ ℤ) :
    ⟪chrBasis n, hf.toLp⟫_ℂ = coef f n := by
  rw [chrBasis, HilbertBasis.coe_mk, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (torMeasure ι) (chr n), hf.coeFn_toLp] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

/-- **Parseval's identity** for two real functions. -/
theorem hasSum_coef {f g : (ι → UnitAddCircle) → ℝ} (hf : MemLp f 2 (torMeasure ι)) (hg : MemLp g 2 (torMeasure ι)) :
    HasSum (fun n => conj (coef f n) * coef g n) ((∫ x, f x * g x ∂torMeasure ι : ℝ) : ℂ) := by
  have hf' : MemLp (fun x => (f x : ℂ)) 2 (torMeasure ι) := hf.ofReal
  have hg' : MemLp (fun x => (g x : ℂ)) 2 (torMeasure ι) := hg.ofReal
  have h1 := chrBasis.hasSum_inner_mul_inner hf'.toLp hg'.toLp
  have h2 : ⟪hf'.toLp, hg'.toLp⟫_ℂ = ((∫ x, f x * g x ∂torMeasure ι : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hf'.coeFn_toLp, hg'.coeFn_toLp] with x h3 h4
    rw [h3, h4, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]
  rw [h2] at h1
  refine h1.congr_fun fun n => ?_
  rw [← inner_chr hf', ← inner_chr hg', inner_conj_symm]

/-- Parseval's identity for the norm. -/
theorem tsum_coef {f : (ι → UnitAddCircle) → ℝ} (hf : MemLp f 2 (torMeasure ι)) :
    ∑' n, ‖coef f n‖ₑ ^ 2 = ENNReal.ofReal (∫ x, f x ^ 2 ∂torMeasure ι) := by
  have h1 := Complex.hasSum_re (hasSum_coef hf hf)
  have h2 : ∀ n, (conj (coef f n) * coef f n).re = ‖coef f n‖ ^ 2 := fun n => by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp only [h2, Complex.ofReal_re, ← pow_two] at h1
  rw [← h1.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg _) h1.summable]
  refine tsum_congr fun n => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end Parseval

variable {Γ : Type*} [Group Γ]

/-- The shift on the product of circles. -/
def torShift (g : Γ) (x : Γ → UnitAddCircle) : Γ → UnitAddCircle := fun a => x (a * g)

theorem torShift_one (x : Γ → UnitAddCircle) : torShift 1 x = x := by funext a; rw [torShift, mul_one]

theorem torShift_mul (g h : Γ) (x : Γ → UnitAddCircle) : torShift (g * h) x = torShift g (torShift h x) := by
  funext a; simp only [torShift, mul_assoc]

/-- The shift as an invertible Borel map. -/
def torShiftEquiv (g : Γ) : (Γ → UnitAddCircle) ≃ᵐ (Γ → UnitAddCircle) where
  toFun := torShift g
  invFun := torShift g⁻¹
  left_inv x := by rw [← torShift_mul, inv_mul_cancel, torShift_one]
  right_inv x := by rw [← torShift_mul, mul_inv_cancel, torShift_one]
  measurable_toFun := Measurable.of_eval fun a => measurable_pi_apply (a * g)
  measurable_invFun := Measurable.of_eval fun a => measurable_pi_apply (a * g⁻¹)

theorem measurePreserving_torShift (g : Γ) : MeasurePreserving (torShiftEquiv g) (torMeasure Γ) (torMeasure Γ) := by
  classical
  refine ⟨(torShiftEquiv g).measurable, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  have h : torShiftEquiv g ⁻¹' Set.pi s t = Set.pi (s.image (· * g)) fun a => t (a * g⁻¹) := by
    ext x
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      mul_inv_cancel_right]
    exact Iff.rfl
  rw [Measure.map_apply (torShiftEquiv g).measurable (MeasurableSet.pi s.countable_toSet ht), h, torMeasure, Measure.infinitePi_pi,
    Finset.prod_image fun a _ b _ hab => mul_right_cancel hab]
  · simp only [mul_inv_cancel_right]
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    rw [mul_inv_cancel_right]; exact ht b hb

/-- The action of `Γ` on the characters. -/
noncomputable def idx (g : Γ) (n : Γ →₀ ℤ) : Γ →₀ ℤ := n.mapDomain fun a => a * g⁻¹

theorem chr_idx (g : Γ) (n : Γ →₀ ℤ) (x : Γ → UnitAddCircle) : chr (idx g n) (torShift g x) = chr n x := by
  rw [chr_apply, idx, Finsupp.prod_mapDomain_index_inj (mul_left_injective g⁻¹), chr_apply]
  refine Finset.prod_congr rfl fun a _ => ?_
  change AddCircle.fourier (n a) (x (a * g⁻¹ * g)) = _
  rw [inv_mul_cancel_right]

/-- The coefficients of the shifted function. -/
theorem coef_shift (g : Γ) (f : (Γ → UnitAddCircle) → ℝ) (n : Γ →₀ ℤ) : coef (fun x => f (torShift g x)) n = coef f (idx g n) := by
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
    ((measurePreserving_torShift g).integral_comp (torShiftEquiv g).measurableEmbedding fun y => conj (chr (idx g n) y) * (f y : ℂ))
  change conj (chr n x) * (f (torShift g x) : ℂ) = conj (chr (idx g n) (torShift g x)) * (f (torShift g x) : ℂ)
  rw [chr_idx]

theorem idx_one (n : Γ →₀ ℤ) : idx 1 n = n := by
  rw [idx]; simp only [inv_one, mul_one]; exact Finsupp.mapDomain_id

theorem idx_mul (g h : Γ) (n : Γ →₀ ℤ) : idx (g * h) n = idx g (idx h n) := by
  rw [idx, idx, idx, ← Finsupp.mapDomain_comp]
  congr 1
  funext a
  simp only [comp_apply, mul_inv_rev, mul_assoc]

theorem idx_zero (g : Γ) : idx g (0 : Γ →₀ ℤ) = 0 := Finsupp.mapDomain_zero

variable (Γ) in
/-- The nontrivial characters. -/
abbrev Nontriv : Type _ := {n : Γ →₀ ℤ // n ≠ 0}

noncomputable instance : MulAction Γ (Nontriv Γ) where
  smul g n := ⟨idx g n, fun h => n.2 (by
    have h1 := congrArg (idx g⁻¹) h
    rwa [← idx_mul, inv_mul_cancel, idx_one, idx_zero] at h1)⟩
  one_smul n := Subtype.ext (idx_one (n : Γ →₀ ℤ))
  mul_smul g h n := Subtype.ext (idx_mul g h (n : Γ →₀ ℤ))

/-- **Finite stabilizers.** An element that fixes a nontrivial character permutes its finite support. -/
theorem finite_stabilizer (n : Nontriv Γ) : (MulAction.stabilizer Γ n : Set Γ).Finite := by
  classical
  obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.2 n.2
  refine ((n.1.support.finite_toSet).image fun b => b⁻¹ * a).subset fun g hg => ?_
  have h1 : idx g (n : Γ →₀ ℤ) = n := congrArg Subtype.val (MulAction.mem_stabilizer_iff.1 hg)
  have h2 : a * g⁻¹ ∈ n.1.support := by
    rw [← h1, idx, Finsupp.mapDomain_support_of_injective (mul_left_injective g⁻¹)]
    exact Finset.mem_image_of_mem _ ha
  exact ⟨a * g⁻¹, h2, by simp only [mul_inv_rev, inv_inv, inv_mul_cancel_right]⟩

variable [Countable Γ]

/-- **The estimate for the shift.** -/
theorem shift_estimate {S : Finset Γ} {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ b : Γ → ℝ≥0∞, ∑ s ∈ S, ∑' g, b g * b (s * g) ≤ ENNReal.ofReal κ * ∑' g, b g ^ 2) {f : (Γ → UnitAddCircle) → ℝ}
    (hf : MemLp f 2 (torMeasure Γ)) (hf0 : ∫ x, f x ∂torMeasure Γ = 0) :
    ∑ s ∈ S, ∫ x, f (torShift s x) * f x ∂torMeasure Γ ≤ κ * ∫ x, f x ^ 2 ∂torMeasure Γ := by
  -- the coefficient of the trivial character is zero
  have h0 : coef f 0 = 0 := by
    rw [coef, integral_congr_ae (g := fun x => (f x : ℂ)) (Filter.Eventually.of_forall fun x => by simp [chr_zero]), integral_complex_ofReal, hf0,
      Complex.ofReal_zero]
  have hrestrict : ∀ w : (Γ →₀ ℤ) → ℝ≥0∞, w 0 = 0 → ∑' n, w n = ∑' n : Nontriv Γ, w n := fun w hw => by
    refine (tsum_subtype_eq_of_support_subset (s := {n : Γ →₀ ℤ | n ≠ 0}) fun n hn => ?_).symm
    rintro rfl; exact hn hw
  -- one letter
  have h1 : ∀ s : Γ, ENNReal.ofReal |∫ x, f (torShift s x) * f x ∂torMeasure Γ| ≤
      ∑' n : Nontriv Γ, ‖coef f n‖ₑ * ‖coef f (s • n : Nontriv Γ)‖ₑ := fun s => by
    have h2 := hasSum_coef hf (hf.comp_measurePreserving (measurePreserving_torShift s))
    have h3 : ∀ n, coef (f ∘ torShiftEquiv s) n = coef f (idx s n) := coef_shift s f
    simp only [h3] at h2
    have h4 : ∫ x, f (torShift s x) * f x ∂torMeasure Γ = ∫ x, f x * (f ∘ torShiftEquiv s) x ∂torMeasure Γ :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
    calc ENNReal.ofReal |∫ x, f (torShift s x) * f x ∂torMeasure Γ|
        = ‖((∫ x, f x * (f ∘ torShiftEquiv s) x ∂torMeasure Γ : ℝ) : ℂ)‖ₑ := by
          rw [h4, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
      _ = ‖∑' n, conj (coef f n) * coef f (idx s n)‖ₑ := by rw [h2.tsum_eq]
      _ ≤ ∑' n, ‖conj (coef f n) * coef f (idx s n)‖ₑ := eNorm_tsum_le_tsum_eNorm
      _ = ∑' n, ‖coef f n‖ₑ * ‖coef f (idx s n)‖ₑ := tsum_congr fun n => by
          rw [eNorm_mul, ← ofReal_norm (conj (coef f n)), RCLike.norm_conj, ofReal_norm]
      _ = _ := hrestrict (fun n => ‖coef f n‖ₑ * ‖coef f (idx s n)‖ₑ) (by rw [h0, eNorm_zero, zero_mul])
  have h2 := kesten_action finite_stabilizer h fun n : Nontriv Γ => ‖coef f n‖ₑ
  have h3 : ∑' n : Nontriv Γ, ‖coef f n‖ₑ ^ 2 = ENNReal.ofReal (∫ x, f x ^ 2 ∂torMeasure Γ) := by
    rw [← tsum_coef hf, hrestrict (fun n => ‖coef f n‖ₑ ^ 2) (by rw [h0, eNorm_zero]; simp)]
  rw [h3, ← ENNReal.ofReal_mul hκ] at h2
  have h4 : ENNReal.ofReal (∑ s ∈ S, |∫ x, f (torShift s x) * f x ∂torMeasure Γ|) ≤ ENNReal.ofReal (κ * ∫ x, f x ^ 2 ∂torMeasure Γ) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
    exact (Finset.sum_le_sum fun s _ => h1 s).trans h2
  have h5 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hκ (integral_nonneg fun x => sq_nonneg _))).1 h4
  exact (Finset.sum_le_sum fun s _ => le_abs_self _).trans h5

end Paper10
