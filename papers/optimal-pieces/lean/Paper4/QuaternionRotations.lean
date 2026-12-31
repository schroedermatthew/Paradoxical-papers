import Paper4.RationalSpheres
import Paper4.Reduction

/-!
# Paper 4: the rotations of space and quaternions (Section 10)

A quaternion `q ≠ 0` gives the rotation `x ↦ q x q⁻¹` of the imaginary quaternions. Every rotation of space has this form, because
it is a product of two reflections. Quaternions with rational coordinates give rational rotations.
-/

namespace Paper4

open Quaternion Topology Filter Module
open scoped RealInnerProductSpace

/-- A nonzero quaternion divided by its norm. -/
noncomputable def unitOf (q : ℍ[ℝ]) (hq : q ≠ 0) : unitQ :=
  ⟨Units.mk0 (‖q‖⁻¹ • q) (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hq)) hq), by
    change normSq (‖q‖⁻¹ • q) = 1
    rw [normSq_eq_norm_mul_self, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hq), one_mul]⟩

open scoped Classical in
/-- The rotation `x ↦ q x q⁻¹`, for `q ≠ 0`. -/
noncomputable def rotQ (q : ℍ[ℝ]) : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  if h : q = 0 then 1 else conj3Hom (unitOf q h)

theorem emb3_rotQ {q : ℍ[ℝ]} (hq : q ≠ 0) (x : EuclideanSpace ℝ (Fin 3)) : emb3 (rotQ q x) * q = q * emb3 x := by
  obtain ⟨u, r, h1, h2⟩ : ∃ (u : unitQ) (r : ℝ), rotQ q = conj3Hom u ∧ q = r • qval u :=
    ⟨unitOf q hq, ‖q‖, dif_neg hq, (smul_inv_smul₀ (norm_ne_zero_iff.2 hq) q).symm⟩
  rw [h1, h2, emb3_conj3Hom, mul_smul_comm, mul_assoc, star_qval_mul, mul_one, smul_mul_assoc]

theorem eq_rotQ {q : ℍ[ℝ]} (hq : q ≠ 0) {ρ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : ∀ x, emb3 (ρ x) * q = q * emb3 x) (x : EuclideanSpace ℝ (Fin 3)) : ρ x = rotQ q x :=
  emb3_injective (mul_right_cancel₀ hq ((h x).trans (emb3_rotQ hq x).symm))

theorem rotQ_mul {p q : ℍ[ℝ]} (hp : p ≠ 0) (hq : q ≠ 0) : rotQ (p * q) = rotQ p * rotQ q := by
  refine LinearIsometryEquiv.ext fun x => (eq_rotQ (mul_ne_zero hp hq) (ρ := fun x => rotQ p (rotQ q x)) (fun x => ?_) x).symm
  rw [← mul_assoc, emb3_rotQ hp, mul_assoc, emb3_rotQ hq, mul_assoc]

theorem rotQ_coe {r : ℝ} (hr : r ≠ 0) : rotQ (r : ℍ[ℝ]) = 1 :=
  LinearIsometryEquiv.ext fun x => (eq_rotQ (fun h => hr (coe_injective (h.trans coe_zero.symm))) (ρ := fun x => x)
    (fun x => (coe_commutes r (emb3 x)).symm) x).symm

theorem rotQ_star {q : ℍ[ℝ]} (hq : q ≠ 0) : rotQ (star q) = (rotQ q)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← rotQ_mul (star_ne_zero.2 hq) hq, star_mul_self, rotQ_coe (normSq_ne_zero.2 hq)]

theorem detOf_rotQ (q : ℍ[ℝ]) : detOf (rotQ q) = 1 := by
  by_cases hq : q = 0
  · rw [show rotQ q = 1 from dif_pos hq, detOf_one]
  by_cases h : (‖q‖ : ℍ[ℝ]) + q = 0
  · -- a real quaternion
    have h1 : q = ((-‖q‖ : ℝ) : ℍ[ℝ]) := by
      rw [coe_neg]
      exact eq_neg_of_add_eq_zero_right h
    rw [h1, rotQ_coe (neg_ne_zero.2 (norm_ne_zero_iff.2 hq)), detOf_one]
  · -- all others are squares up to a real factor
    have hr : ‖q‖ * ‖q‖ = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by rw [← normSq_eq_norm_mul_self, normSq_def']
    have h1 : ((‖q‖ : ℍ[ℝ]) + q) * ((‖q‖ : ℍ[ℝ]) + q) = ((2 * (‖q‖ + q.re) : ℝ) : ℍ[ℝ]) * q := by
      ext
      · simp only [re_mul, re_add, imI_add, imJ_add, imK_add, re_coe, imI_coe, imJ_coe, imK_coe]
        linear_combination hr
      · simp only [imI_mul, re_add, imI_add, imJ_add, imK_add, re_coe, imI_coe, imJ_coe, imK_coe]
        ring
      · simp only [imJ_mul, re_add, imI_add, imJ_add, imK_add, re_coe, imI_coe, imJ_coe, imK_coe]
        ring
      · simp only [imK_mul, re_add, imI_add, imJ_add, imK_add, re_coe, imI_coe, imJ_coe, imK_coe]
        ring
    have h2 : 2 * (‖q‖ + q.re) ≠ 0 := by
      intro h2
      rw [h2, coe_zero, zero_mul] at h1
      exact h (mul_self_eq_zero.1 h1)
    have h2' : ((2 * (‖q‖ + q.re) : ℝ) : ℍ[ℝ]) ≠ 0 := fun h3 => h2 (coe_injective (h3.trans coe_zero.symm))
    have h3 : rotQ q = rotQ ((‖q‖ : ℍ[ℝ]) + q) * rotQ ((‖q‖ : ℍ[ℝ]) + q) := by
      rw [← rotQ_mul h h, h1, rotQ_mul h2' hq, rotQ_coe h2, one_mul]
    rw [h3, detOf_mul, detOf_mul_self]

theorem emb3_sub (x y : EuclideanSpace ℝ (Fin 3)) : emb3 (x - y) = emb3 x - emb3 y := by ext <;> simp [emb3]

theorem emb3_eq {q : ℍ[ℝ]} (hq : q ≠ 0) (x : EuclideanSpace ℝ (Fin 3)) : emb3 (rotQ q x) = q * emb3 x * q⁻¹ := by
  rw [← emb3_rotQ hq, mul_assoc, mul_inv_cancel₀ hq, mul_one]

/-- The rotation depends continuously on the quaternion. -/
theorem tendsto_rotQ {Ω : Type*} {f : Filter Ω} {q : Ω → ℍ[ℝ]} {Q : ℍ[ℝ]} (hQ : Q ≠ 0) (h : Tendsto q f (𝓝 Q))
    (x : EuclideanSpace ℝ (Fin 3)) : Tendsto (fun ω => rotQ (q ω) x) f (𝓝 (rotQ Q x)) := by
  have h3 : Tendsto (fun ω => q ω * emb3 x * (q ω)⁻¹) f (𝓝 (Q * emb3 x * Q⁻¹)) := (h.mul_const _).mul (h.inv₀ hQ)
  have h4 : Tendsto (fun ω => emb3 (rotQ (q ω) x)) f (𝓝 (emb3 (rotQ Q x))) := by
    rw [emb3_eq hQ]
    exact h3.congr' ((h.eventually_ne hQ).mono fun ω hω => (emb3_eq hω x).symm)
  rw [tendsto_iff_norm_sub_tendsto_zero] at h4 ⊢
  refine h4.congr fun ω => ?_
  rw [← emb3_sub, norm_emb3]

section Axis

/-- The quaternion of the rotation through `a` about the third axis. -/
noncomputable def axisQ (a : ℝ) : ℍ[ℝ] := ⟨Real.cos (a / 2), 0, 0, Real.sin (a / 2)⟩

theorem axisQ_ne_zero (a : ℝ) : axisQ a ≠ 0 := by
  intro h
  have h1 : Real.cos (a / 2) = 0 := congrArg QuaternionAlgebra.re h
  have h2 : Real.sin (a / 2) = 0 := congrArg QuaternionAlgebra.imK h
  have h3 := Real.sin_sq_add_cos_sq (a / 2)
  rw [h1, h2] at h3
  norm_num at h3

theorem rotQ_axisQ (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : rotQ (axisQ a) x =
    !₂[Real.cos a * x 0 - Real.sin a * x 1, Real.sin a * x 0 + Real.cos a * x 1, x 2] := by
  refine (eq_rotQ (axisQ_ne_zero a) (ρ := fun x => !₂[Real.cos a * x 0 - Real.sin a * x 1,
    Real.sin a * x 0 + Real.cos a * x 1, x 2]) (fun x => ?_) x).symm
  have h1 := Real.sin_sq_add_cos_sq (a / 2)
  have h2 : Real.cos a = Real.cos (a / 2) ^ 2 - Real.sin (a / 2) ^ 2 := by
    rw [← Real.cos_two_mul']
    congr 1
    ring
  have h3 : Real.sin a = 2 * Real.sin (a / 2) * Real.cos (a / 2) := by
    rw [← Real.sin_two_mul]
    congr 1
    ring
  rw [h2, h3]
  set c := Real.cos (a / 2)
  set s := Real.sin (a / 2)
  ext
  · simp [emb3, axisQ]
    ring
  · simp [emb3, axisQ]
    linear_combination (c * x 0 - s * x 1) * h1
  · simp [emb3, axisQ]
    linear_combination (s * x 0 + c * x 1) * h1
  · simp [emb3, axisQ]
    ring

end Axis

section Surjective

/-- A reflection is minus a rotation through `π`. -/
theorem mirror_eq {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) (x : EuclideanSpace ℝ (Fin 3)) :
    mirror v x = -rotQ (emb3 v) x := by
  have hV : emb3 v ≠ 0 := fun h => hv (emb3_injective (h.trans (by ext <;> simp [emb3])))
  have h1 := eq_rotQ hV (ρ := fun x => -mirror v x) (fun x => by
    have h2 : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [sq_abs]
    have h3 : ⟪v, x⟫ = v 0 * x 0 + v 1 * x 1 + v 2 * x 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp
      ring
    have h4 : (2 * (⟪v, x⟫ / ‖v‖ ^ 2)) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) = 2 * (v 0 * x 0 + v 1 * x 1 + v 2 * x 2) := by
      rw [← h2, ← h3, mul_assoc, div_mul_cancel₀]
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
    rw [mirror_apply]
    generalize 2 * (⟪v, x⟫ / ‖v‖ ^ 2) = κ at h4
    ext
    · simp [emb3]
      linear_combination -h4
    · simp [emb3]
      ring
    · simp [emb3]
      ring
    · simp [emb3]
      ring) x
  rw [← h1, neg_neg]

/-- **Every rotation of space comes from a quaternion.** -/
theorem exists_rotQ {ρ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)} (h : detOf ρ = 1) :
    ∃ q : ℍ[ℝ], q ≠ 0 ∧ ρ = rotQ q := by
  have key : ∀ l : List (EuclideanSpace ℝ (Fin 3)), ∃ q : ℍ[ℝ], q ≠ 0 ∧
      ((∀ x, (l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod x = rotQ q x) ∨
        ∀ x, (l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod x = -rotQ q x) := by
    intro l
    induction l with
    | nil => exact ⟨1, one_ne_zero, Or.inl fun x => by rw [← coe_one, rotQ_coe one_ne_zero]; rfl⟩
    | cons v l ih =>
      obtain ⟨q, hq, h1⟩ := ih
      have hcons : ∀ x, ((v :: l).map fun v => (ℝ ∙ v)ᗮ.reflection).prod x =
          mirror v ((l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod x) := fun x => by
        rw [List.map_cons, List.prod_cons]
        rfl
      by_cases hv : v = 0
      · have h2 : ∀ x, mirror v x = x := fun x => by rw [mirror_apply, hv, smul_zero, sub_zero]
        refine ⟨q, hq, h1.imp (fun h3 x => ?_) fun h3 x => ?_⟩
        · rw [hcons, h2, h3]
        · rw [hcons, h2, h3]
      · have hV : emb3 v ≠ 0 := fun h => hv (emb3_injective (h.trans (by ext <;> simp [emb3])))
        refine ⟨emb3 v * q, mul_ne_zero hV hq, h1.symm.imp (fun h3 x => ?_) fun h3 x => ?_⟩
        · rw [hcons, h3, mirror_eq hv, map_neg, neg_neg, rotQ_mul hV hq]
          rfl
        · rw [hcons, h3, mirror_eq hv, rotQ_mul hV hq]
          rfl
  obtain ⟨l, -, hl⟩ := ρ.reflections_generate_dim
  obtain ⟨q, hq, h1 | h1⟩ := key l
  · exact ⟨q, hq, LinearIsometryEquiv.ext fun x => by rw [hl]; exact h1 x⟩
  · exfalso
    have h2 : (ρ.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
        -((rotQ q).toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
      ext1 x
      change ρ x = -rotQ q x
      rw [hl]
      exact h1 x
    have h3 : detOf (rotQ q) = 1 := detOf_rotQ q
    rw [detOf, h2, ← neg_one_smul ℝ, LinearMap.det_smul, finrank_euclideanSpace_fin] at h
    rw [detOf] at h3
    rw [h3] at h
    norm_num at h

end Surjective

section Rational

/-- Quaternions with rational coordinates. -/
def IsRatQ (q : ℍ[ℝ]) : Prop := ∃ p : ℍ[ℚ], mapH (Rat.castHom ℝ) p = q

theorem rotQ_mem_ratPoints {q : ℍ[ℝ]} (hq : q ≠ 0) (h : IsRatQ q) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ ratPoints (Fin 3)) :
    rotQ q x ∈ ratPoints (Fin 3) := by
  obtain ⟨p, rfl⟩ := h
  choose y hy using hx
  have h1 : emb3 x = mapH (Rat.castHom ℝ) ⟨0, y 0, y 1, y 2⟩ := by ext <;> simp [emb3, mapH, hy]
  have h2 : star (mapH (Rat.castHom ℝ) p) = mapH (Rat.castHom ℝ) (star p) := by ext <;> simp [mapH]
  have h3 : normSq (mapH (Rat.castHom ℝ) p) = ((normSq p : ℚ) : ℝ) := by
    rw [normSq_def', normSq_def']
    simp [mapH]
  have h4 : normSq (mapH (Rat.castHom ℝ) p) ≠ 0 := normSq_ne_zero.2 hq
  have h5 : normSq (mapH (Rat.castHom ℝ) p) • emb3 (rotQ (mapH (Rat.castHom ℝ) p) x) =
      mapH (Rat.castHom ℝ) (p * ⟨0, y 0, y 1, y 2⟩ * star p) := by
    rw [_root_.map_mul, _root_.map_mul, ← h1, ← h2, ← emb3_rotQ hq, mul_assoc, self_mul_star, mul_coe_eq_smul]
  have h6 : ∀ (a : ℝ) (b : ℚ), normSq (mapH (Rat.castHom ℝ) p) * a = b → ∃ c : ℚ, a = c := by
    intro a b hab
    refine ⟨(normSq p)⁻¹ * b, ?_⟩
    rw [h3] at h4 hab
    push_cast
    rw [← hab, inv_mul_cancel_left₀ h4]
  intro i
  fin_cases i
  · exact h6 _ _ (congrArg QuaternionAlgebra.imI h5)
  · exact h6 _ _ (congrArg QuaternionAlgebra.imJ h5)
  · exact h6 _ _ (congrArg QuaternionAlgebra.imK h5)

theorem IsRatQ.star {q : ℍ[ℝ]} (h : IsRatQ q) : IsRatQ (star q) := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨Star.star p, by ext <;> simp [mapH]⟩

theorem rotQ_mem_ratRotations {q : ℍ[ℝ]} (hq : q ≠ 0) (h : IsRatQ q) : rotQ q ∈ ratRotations 3 := by
  refine ⟨detOf_rotQ q, fun x => ⟨fun hx => ?_, rotQ_mem_ratPoints hq h⟩⟩
  have h1 := rotQ_mem_ratPoints (star_ne_zero.2 hq) h.star hx
  rw [rotQ_star hq] at h1
  change (rotQ q).symm (rotQ q x) ∈ _ at h1
  rwa [LinearIsometryEquiv.symm_apply_apply] at h1

end Rational

end Paper4
