import Paper4.Shell
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Paper 4: the volume of a wedge (Section 9.9)

The points `y` with `⟪y, u⟫ ≤ 0` and `⟪y, v⟫ ≤ 0` form a wedge with the angle `π - angle u v`. So they have the part
`(π - angle u v) / (2 π)` of the volume of a set that is invariant under rotations. For the proof we look at the polar angle in the
plane of `u` and `v`. Its distribution on the circle is invariant under rotations, so it is a multiple of the length.
-/

namespace Paper4

open MeasureTheory Set Metric Module InnerProductGeometry
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Mirror

/-- The reflection that changes the sign of `f`. -/
noncomputable def signAt (f : E) : E ≃ₗᵢ[ℝ] E := (ℝ ∙ f)ᗮ.reflection

theorem inner_signAt (f x z : E) : ⟪z, signAt f x⟫ = ⟪z, x⟫ - 2 * (⟪f, x⟫ / ‖f‖ ^ 2) * ⟪z, f⟫ := by
  have h : signAt f x = x - (2 * (⟪f, x⟫ / ‖f‖ ^ 2)) • f := by
    rw [signAt, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, neg_sub, two_smul,
      ← add_smul, ← two_mul]
    rfl
  rw [h, inner_sub_right, real_inner_smul_right]

end Mirror

section Plane

/-- The coordinates with respect to `e` and `f`, as a complex number. -/
noncomputable def planar (e f y : E) : ℂ := ⟨⟪e, y⟫, ⟪f, y⟫⟩

theorem continuous_planar (e f : E) : Continuous (planar e f) := by
  have h1 : planar e f = fun y => (⟪e, y⟫ : ℂ) + (⟪f, y⟫ : ℂ) * Complex.I := funext fun y => Complex.mk_eq_add_mul_I _ _
  rw [h1]
  fun_prop

/-- The rotation through the angle `a` in the plane of `e` and `f`, as a product of two reflections. -/
noncomputable def planeRot (e f : E) (a : ℝ) : E ≃ₗᵢ[ℝ] E :=
  (signAt f).trans (signAt (Real.cos (a / 2) • f - Real.sin (a / 2) • e))

theorem planar_planeRot {e f : E} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫ = 0) (a : ℝ) (y : E) :
    planar e f (planeRot e f a y) = Complex.exp (a * Complex.I) * planar e f y := by
  have hfe : ⟪f, e⟫ = 0 := by rw [real_inner_comm, hef]
  have hff : ⟪f, f⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hf, one_pow]
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have h2a : a = 2 * (a / 2) := by ring
  have hca : Real.cos a = Real.cos (a / 2) ^ 2 - Real.sin (a / 2) ^ 2 := by
    conv_lhs => rw [h2a]
    exact Real.cos_two_mul' _
  have hsa : Real.sin a = 2 * Real.sin (a / 2) * Real.cos (a / 2) := by
    conv_lhs => rw [h2a]
    exact Real.sin_two_mul _
  have hcs : Real.sin (a / 2) ^ 2 + Real.cos (a / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  obtain ⟨n, hn⟩ : ∃ n, n = Real.cos (a / 2) • f - Real.sin (a / 2) • e := ⟨_, rfl⟩
  have hnf : ⟪n, f⟫ = Real.cos (a / 2) := by
    rw [hn, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hff, hef]
    ring
  have hne : ⟪n, e⟫ = -Real.sin (a / 2) := by
    rw [hn, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hfe, hee]
    ring
  have hnn : ‖n‖ ^ 2 = 1 := by
    calc ‖n‖ ^ 2 = ⟪n, Real.cos (a / 2) • f - Real.sin (a / 2) • e⟫ := by rw [← hn, real_inner_self_eq_norm_sq]
      _ = Real.cos (a / 2) * ⟪n, f⟫ - Real.sin (a / 2) * ⟪n, e⟫ := by
        rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
      _ = 1 := by
        rw [hnf, hne]
        linarith
  have h1 : ∀ z, ⟪z, planeRot e f a y⟫ = ⟪z, signAt f y⟫ - 2 * ⟪n, signAt f y⟫ * ⟪z, n⟫ := fun z => by
    change ⟪z, signAt (Real.cos (a / 2) • f - Real.sin (a / 2) • e) (signAt f y)⟫ = _
    rw [← hn, inner_signAt, hnn, div_one]
  have h2 : ∀ z, ⟪z, signAt f y⟫ = ⟪z, y⟫ - 2 * ⟪f, y⟫ * ⟪z, f⟫ := fun z => by rw [inner_signAt, hf, one_pow, div_one]
  have h3 : ⟪n, y⟫ = Real.cos (a / 2) * ⟪f, y⟫ - Real.sin (a / 2) * ⟪e, y⟫ := by
    rw [hn, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  apply Complex.ext
  · rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    change ⟪e, planeRot e f a y⟫ = Real.cos a * ⟪e, y⟫ - Real.sin a * ⟪f, y⟫
    rw [h1, h2, h2, h3, hnf, real_inner_comm n e, hne, hef, hca, hsa]
    linear_combination -⟪e, y⟫ * hcs
  · rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    change ⟪f, planeRot e f a y⟫ = Real.cos a * ⟪f, y⟫ + Real.sin a * ⟪e, y⟫
    rw [h1, h2, h2, h3, hnf, real_inner_comm n f, hnf, hff, hca, hsa]
    linear_combination ⟪f, y⟫ * hcs

end Plane

variable [FiniteDimensional ℝ E]

/-- For two vectors `u`, `v` there are orthogonal unit vectors `e`, `f` such that `e` has the direction of `u`, and `v` has the direction
`cos θ • e - sin θ • f` for the angle `θ` between `u` and `v`. -/
theorem exists_frame (hE : 2 ≤ finrank ℝ E) {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) : ∃ e f : E, ‖e‖ = 1 ∧ ‖f‖ = 1 ∧ ⟪e, f⟫ = 0 ∧
    u = ‖u‖ • e ∧ v = ‖v‖ • (Real.cos (angle u v) • e - Real.sin (angle u v) • f) := by
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  set θ := angle u v with hθ
  obtain ⟨e, hedef⟩ : ∃ e, e = ‖u‖⁻¹ • u := ⟨_, rfl⟩
  obtain ⟨v', hvdef⟩ : ∃ v', v' = ‖v‖⁻¹ • v := ⟨_, rfl⟩
  have he : ‖e‖ = 1 := by
    rw [hedef]
    exact norm_smul_inv_norm hu
  have hv1 : ‖v'‖ = 1 := by
    rw [hvdef]
    exact norm_smul_inv_norm hv
  have hue : u = ‖u‖ • e := by rw [hedef, smul_inv_smul₀ hu'.ne']
  have hvv : v = ‖v‖ • v' := by rw [hvdef, smul_inv_smul₀ hv'.ne']
  have hev : ⟪e, v'⟫ = Real.cos θ := by
    rw [hedef, hvdef, real_inner_smul_left, real_inner_smul_right, hθ, cos_angle]
    field_simp
  obtain ⟨g, hgdef⟩ : ∃ g, g = v' - Real.cos θ • e := ⟨_, rfl⟩
  have hge : ⟪e, g⟫ = 0 := by
    rw [hgdef, inner_sub_right, real_inner_smul_right, hev, real_inner_self_eq_norm_sq, he]
    ring
  have hsin : 0 ≤ Real.sin θ := sin_angle_nonneg u v
  have hg : ‖g‖ = Real.sin θ := by
    have h1 : ‖g‖ ^ 2 = Real.sin θ ^ 2 := by
      rw [hgdef, norm_sub_sq_real, real_inner_smul_right, real_inner_comm e v', hev, norm_smul, hv1, he, Real.norm_eq_abs, mul_one, sq_abs]
      have := Real.sin_sq_add_cos_sq θ
      linarith
    exact (pow_left_inj₀ (norm_nonneg _) hsin two_ne_zero).1 h1
  by_cases h0 : Real.sin θ = 0
  · -- `u` and `v` are parallel
    have hg0 : g = 0 := norm_eq_zero.1 (hg.trans h0)
    obtain ⟨f, hf, hfe⟩ := exists_halfspaces (fun t : Bool => cond t e (-e)) (by
      rw [Nat.card_eq_fintype_card, Fintype.card_bool]
      exact hE) (by omega) zero_le_one
    refine ⟨e, f, he, hf, ?_, hue, ?_⟩
    · have h1 : ⟪f, e⟫ ≤ 0 := hfe true
      have h2 : ⟪f, -e⟫ ≤ 0 := hfe false
      rw [inner_neg_right] at h2
      rw [real_inner_comm]
      linarith
    · rw [h0, zero_smul, sub_zero]
      have h3 : v' = Real.cos θ • e := sub_eq_zero.1 (hgdef.symm.trans hg0)
      rw [← h3]
      exact hvv
  · refine ⟨e, -((Real.sin θ)⁻¹ • g), he, ?_, ?_, hue, ?_⟩
    · rw [norm_neg, norm_smul, hg, norm_inv, Real.norm_of_nonneg hsin, inv_mul_cancel₀ h0]
    · rw [inner_neg_right, real_inner_smul_right, hge, mul_zero, neg_zero]
    · rw [smul_neg, smul_inv_smul₀ h0, sub_neg_eq_add, hgdef, add_sub_cancel]
      exact hvv

variable [MeasurableSpace E] [BorelSpace E]

theorem planar_ne_zero {e : E} (he : e ≠ 0) (f : E) : ∀ᵐ y : E, planar e f y ≠ 0 := by
  have h1 : volume ((ℝ ∙ e)ᗮ : Set E) = 0 := Measure.addHaar_submodule volume _ fun h => he (by
    have h2 : e ∈ (ℝ ∙ e)ᗮ := h ▸ Submodule.mem_top
    exact inner_self_eq_zero.1 (Submodule.mem_orthogonal_singleton_iff_inner_right.1 h2))
  refine (measure_eq_zero_iff_ae_notMem.1 h1).mono fun y hy h => hy ?_
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (congrArg Complex.re h)

/-- **The volume of a wedge.** If `S` is invariant under rotations, then the points `y` of `S` with `⟪y, u⟫ ≤ 0` and `⟪y, v⟫ ≤ 0` have at
least the volume `(π - angle u v) / (2 π) * volume S`. -/
theorem volume_wedge (hE : 2 ≤ finrank ℝ E) {S : Set E} (hS : MeasurableSet S) (hfin : volume S ≠ ⊤)
    (hSn : ∀ x y : E, ‖x‖ = ‖y‖ → x ∈ S → y ∈ S) {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    ENNReal.ofReal ((Real.pi - angle u v) / (2 * Real.pi)) * volume S ≤ volume (S ∩ {y | ⟪y, u⟫ ≤ 0 ∧ ⟪y, v⟫ ≤ 0}) := by
  obtain ⟨e, f, he, hf, hef, hue, hvf⟩ := exists_frame hE hu hv
  have hθ0 : 0 ≤ angle u v := angle_nonneg u v
  have hθ1 : angle u v ≤ Real.pi := angle_le_pi u v
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = angle u v := ⟨_, rfl⟩
  rw [← hθ] at hvf hθ0 hθ1 ⊢
  haveI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  -- the polar angle in the plane of `u` and `v`
  let A : E → AddCircle (2 * Real.pi) := fun y => ((planar e f y).arg : AddCircle (2 * Real.pi))
  have hA : Measurable A := AddCircle.measurable_mk'.comp (Complex.measurable_arg.comp (continuous_planar e f).measurable)
  haveI : IsFiniteMeasure (volume.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hfin.lt_top⟩
  let ν : Measure (AddCircle (2 * Real.pi)) := (volume.restrict S).map A
  -- its distribution is invariant under rotations
  have hrot : ∀ (a : ℝ) (y : E), planar e f y ≠ 0 → (a : AddCircle (2 * Real.pi)) + A y = A (planeRot e f a y) := by
    intro a y hy
    have h1 := Complex.arg_mul_coe_angle (Complex.exp_ne_zero (a * Complex.I)) hy
    have h2 := Complex.arg_cos_add_sin_mul_I_coe_angle (a : Real.Angle)
    rw [Real.Angle.cos_coe, Real.Angle.sin_coe, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I] at h2
    rw [h2, ← planar_planeRot he hf hef] at h1
    exact h1.symm
  haveI : ν.IsAddLeftInvariant := ⟨fun g => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective g
    have h1 : MeasurePreserving (planeRot e f a) (volume.restrict S) (volume.restrict S) := by
      have h2 := (planeRot e f a).measurePreserving.restrict_preimage hS
      have h3 : planeRot e f a ⁻¹' S = S := by
        ext y
        exact ⟨hSn _ _ ((planeRot e f a).norm_map y), hSn _ _ ((planeRot e f a).norm_map y).symm⟩
      rwa [h3] at h2
    change ((volume.restrict S).map A).map (fun g => (a : AddCircle (2 * Real.pi)) + g) = (volume.restrict S).map A
    rw [Measure.map_map (measurable_const_add _) hA]
    conv_rhs => rw [← h1.map_eq, Measure.map_map hA h1.measurable]
    refine Measure.map_congr (ae_restrict_of_ae ((planar_ne_zero (norm_ne_zero_iff.1 (he ▸ one_ne_zero)) f).mono fun y hy => ?_))
    exact hrot a y hy⟩
  -- so it is a multiple of the length
  obtain ⟨c, hc⟩ : ∃ c : NNReal, ν = c • (volume : Measure (AddCircle (2 * Real.pi))) :=
    ⟨_, Measure.isAddInvariant_eq_smul_of_compactSpace ν volume⟩
  have h1 : volume S = c * ENNReal.ofReal (2 * Real.pi) := by
    have h2 : ν univ = volume S := by
      change (volume.restrict S).map A univ = _
      rw [Measure.map_apply hA MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
    rw [← h2, hc, Measure.smul_apply, AddCircle.measure_univ]
    rfl
  -- the arc that belongs to the wedge
  let B : Set (AddCircle (2 * Real.pi)) := closedBall ((Real.pi - θ / 2 : ℝ) : AddCircle (2 * Real.pi)) ((Real.pi - θ) / 2)
  have h2 : volume (A ⁻¹' B ∩ S) = c * ENNReal.ofReal (Real.pi - θ) := by
    have h3 : ν B = volume (A ⁻¹' B ∩ S) := by
      change (volume.restrict S).map A B = _
      rw [Measure.map_apply hA measurableSet_closedBall, Measure.restrict_apply (hA measurableSet_closedBall)]
    rw [← h3, hc, Measure.smul_apply, AddCircle.volume_closedBall, mul_div_cancel₀ _ two_ne_zero, min_eq_right (by linarith)]
    rfl
  have h3 : A ⁻¹' B ∩ S ⊆ S ∩ {y | ⟪y, u⟫ ≤ 0 ∧ ⟪y, v⟫ ≤ 0} := by
    rintro y ⟨hy, hyS⟩
    have h4 : (planar e f y).arg ∈ ((↑) : ℝ → AddCircle (2 * Real.pi)) ⁻¹' B := hy
    rw [AddCircle.coe_real_preimage_closedBall_eq_iUnion] at h4
    obtain ⟨z, hz⟩ := mem_iUnion.1 h4
    rw [mem_closedBall, Real.dist_eq, abs_le, zsmul_eq_mul] at hz
    obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = (planar e f y).arg - z * (2 * Real.pi) := ⟨_, rfl⟩
    have hψ' : (planar e f y).arg = ψ + z * (2 * Real.pi) := by rw [hψ, sub_add_cancel]
    rw [hψ'] at hz
    have h5 : ⟪e, y⟫ = ‖planar e f y‖ * Real.cos ψ := by
      have h6 := Complex.norm_mul_cos_arg (planar e f y)
      rw [hψ', Real.cos_add_int_mul_two_pi] at h6
      exact h6.symm
    have h6 : ⟪f, y⟫ = ‖planar e f y‖ * Real.sin ψ := by
      have h6 := Complex.norm_mul_sin_arg (planar e f y)
      rw [hψ', Real.sin_add_int_mul_two_pi] at h6
      exact h6.symm
    have h7 : Real.cos ψ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hz.1]) (by linarith [hz.2])
    have h8 : Real.cos (θ + ψ) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hz.1]) (by linarith [hz.2])
    refine ⟨hyS, ?_, ?_⟩
    · rw [hue, real_inner_smul_right, real_inner_comm, h5]
      exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) h7)
    · have h9 : ⟪y, v⟫ = ‖v‖ * (‖planar e f y‖ * Real.cos (θ + ψ)) := by
        rw [hvf, real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm e y,
          real_inner_comm f y, h5, h6, Real.cos_add, ← hvf]
        ring
      rw [h9]
      exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) h8)
  calc ENNReal.ofReal ((Real.pi - θ) / (2 * Real.pi)) * volume S = c * ENNReal.ofReal (Real.pi - θ) := by
        rw [h1, mul_left_comm, ← ENNReal.ofReal_mul (div_nonneg (sub_nonneg.2 hθ1) Real.two_pi_pos.le),
          div_mul_cancel₀ _ Real.two_pi_pos.ne']
    _ = volume (A ⁻¹' B ∩ S) := h2.symm
    _ ≤ _ := measure_mono h3

end Paper4
