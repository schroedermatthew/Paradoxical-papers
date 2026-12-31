import Paper4.QuaternionRotations
import Paper4.BlockFour

/-!
# Paper 4: rotations of four-space (Sections 8 and 9)

Two quaternions `p` and `q` different from zero give the rotation `x ↦ p x q* / (|p| |q|)` of the quaternions. The rotations through
two angles in the first and in the second coordinate plane have this form.
-/

namespace Paper4

open Quaternion Topology Filter
open scoped RealInnerProductSpace

local notation "𝔽" => EuclideanSpace ℝ (Fin 4)

open scoped Classical in
/-- The rotation `x ↦ p x q* / (|p| |q|)`, for `p, q ≠ 0`. -/
noncomputable def rot4 (p : ℍ[ℝ] × ℍ[ℝ]) : 𝔽 ≃ₗᵢ[ℝ] 𝔽 :=
  if h : p.1 ≠ 0 ∧ p.2 ≠ 0 then two4Hom (unitOf p.1 h.1, unitOf p.2 h.2) else 1

theorem qval_unitOf {q : ℍ[ℝ]} (hq : q ≠ 0) : qval (unitOf q hq) = ‖q‖⁻¹ • q := rfl

theorem emb4_rot4 {p : ℍ[ℝ] × ℍ[ℝ]} (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0) (x : 𝔽) :
    emb4 (rot4 p x) = (‖p.1‖ * ‖p.2‖)⁻¹ • (p.1 * emb4 x * star p.2) := by
  rw [rot4, dif_pos ⟨h1, h2⟩]
  change emb4 (two4 _ x) = _
  rw [emb4_two4, qval_unitOf, qval_unitOf, Quaternion.star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv]

theorem emb4_sub (x y : 𝔽) : emb4 (x - y) = emb4 x - emb4 y := by ext <;> simp [emb4]

theorem emb4_neg (x : 𝔽) : emb4 (-x) = -emb4 x := by ext <;> simp [emb4]

theorem emb4_zero : emb4 0 = 0 := by ext <;> simp [emb4]

theorem emb4_eq_zero {x : 𝔽} : emb4 x = 0 ↔ x = 0 :=
  ⟨fun h => emb4_injective (h.trans emb4_zero.symm), fun h => h ▸ emb4_zero⟩

/-- The rotation depends continuously on the quaternions. -/
theorem tendsto_rot4 {Ω : Type*} {f : Filter Ω} {p : Ω → ℍ[ℝ] × ℍ[ℝ]} {P : ℍ[ℝ] × ℍ[ℝ]} (h1 : P.1 ≠ 0) (h2 : P.2 ≠ 0)
    (h : Tendsto p f (𝓝 P)) (x : 𝔽) : Tendsto (fun ω => rot4 (p ω) x) f (𝓝 (rot4 P x)) := by
  have hp1 : Tendsto (fun ω => (p ω).1) f (𝓝 P.1) := (continuous_fst.tendsto P).comp h
  have hp2 : Tendsto (fun ω => (p ω).2) f (𝓝 P.2) := (continuous_snd.tendsto P).comp h
  have h3 : Tendsto (fun ω => (‖(p ω).1‖ * ‖(p ω).2‖)⁻¹ • ((p ω).1 * emb4 x * star (p ω).2)) f
      (𝓝 ((‖P.1‖ * ‖P.2‖)⁻¹ • (P.1 * emb4 x * star P.2))) := by
    refine Tendsto.smul ?_ ((hp1.mul_const _).mul ((continuous_star.tendsto _).comp hp2))
    exact (hp1.norm.mul hp2.norm).inv₀ (mul_ne_zero (norm_ne_zero_iff.2 h1) (norm_ne_zero_iff.2 h2))
  have h4 : Tendsto (fun ω => emb4 (rot4 (p ω) x)) f (𝓝 (emb4 (rot4 P x))) := by
    rw [emb4_rot4 h1 h2]
    refine h3.congr' ?_
    filter_upwards [hp1.eventually_ne h1, hp2.eventually_ne h2] with ω h5 h6
    exact (emb4_rot4 h5 h6 x).symm
  rw [tendsto_iff_norm_sub_tendsto_zero] at h4 ⊢
  refine h4.congr fun ω => ?_
  rw [← emb4_sub, norm_emb4]

section Torus

/-- The quaternion `cos t + i sin t`. -/
noncomputable def cisQ (t : ℝ) : ℍ[ℝ] := ⟨Real.cos t, Real.sin t, 0, 0⟩

theorem norm_cisQ (t : ℝ) : ‖cisQ t‖ = 1 := by
  have h1 : normSq (cisQ t) = 1 := by
    rw [normSq_def']
    simp [cisQ]
  rw [normSq_eq_norm_mul_self] at h1
  nlinarith [norm_nonneg (cisQ t)]

theorem cisQ_ne_zero (t : ℝ) : cisQ t ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_cisQ]; exact one_ne_zero)

/-- The pair of quaternions for the angles `a` and `b`. -/
noncomputable def torusQ (a b : ℝ) : ℍ[ℝ] × ℍ[ℝ] := (cisQ ((b + a) / 2), cisQ ((b - a) / 2))

theorem torusQ_ne_zero (a b : ℝ) : (torusQ a b).1 ≠ 0 ∧ (torusQ a b).2 ≠ 0 := ⟨cisQ_ne_zero _, cisQ_ne_zero _⟩

/-- The rotation through `a` in the first and through `b` in the second coordinate plane. -/
noncomputable def torus (a b : ℝ) : 𝔽 ≃ₗᵢ[ℝ] 𝔽 := rot4 (torusQ a b)

theorem torus_apply (a b : ℝ) (x : 𝔽) : torus a b x =
    !₂[Real.cos a * x 0 - Real.sin a * x 1, Real.sin a * x 0 + Real.cos a * x 1,
      Real.cos b * x 2 - Real.sin b * x 3, Real.sin b * x 2 + Real.cos b * x 3] := by
  apply emb4_injective
  rw [torus, emb4_rot4 (torusQ_ne_zero a b).1 (torusQ_ne_zero a b).2]
  have h1 : (‖(torusQ a b).1‖ * ‖(torusQ a b).2‖)⁻¹ = 1 := by rw [torusQ, norm_cisQ, norm_cisQ, mul_one, inv_one]
  rw [h1, one_smul]
  have hca : Real.cos a = Real.cos ((b + a) / 2) * Real.cos ((b - a) / 2) + Real.sin ((b + a) / 2) * Real.sin ((b - a) / 2) := by
    rw [← Real.cos_sub]
    congr 1
    ring
  have hsa : Real.sin a = Real.sin ((b + a) / 2) * Real.cos ((b - a) / 2) - Real.cos ((b + a) / 2) * Real.sin ((b - a) / 2) := by
    rw [← Real.sin_sub]
    congr 1
    ring
  have hcb : Real.cos b = Real.cos ((b + a) / 2) * Real.cos ((b - a) / 2) - Real.sin ((b + a) / 2) * Real.sin ((b - a) / 2) := by
    rw [← Real.cos_add]
    congr 1
    ring
  have hsb : Real.sin b = Real.sin ((b + a) / 2) * Real.cos ((b - a) / 2) + Real.cos ((b + a) / 2) * Real.sin ((b - a) / 2) := by
    rw [← Real.sin_add]
    congr 1
    ring
  rw [hca, hsa, hcb, hsb]
  set c := Real.cos ((b + a) / 2)
  set s := Real.sin ((b + a) / 2)
  set c' := Real.cos ((b - a) / 2)
  set s' := Real.sin ((b - a) / 2)
  ext <;> simp [emb4, torusQ, cisQ] <;> ring

theorem torus_add (a b a' b' : ℝ) (x : 𝔽) : torus (a + a') (b + b') x = torus a b (torus a' b' x) := by
  rw [torus_apply, torus_apply, torus_apply, Real.cos_add, Real.sin_add, Real.cos_add, Real.sin_add]
  ext i
  fin_cases i <;> simp <;> ring

theorem torus_zero (x : 𝔽) : torus 0 0 x = x := by
  rw [torus_apply]
  ext i
  fin_cases i <;> simp

end Torus

end Paper4
