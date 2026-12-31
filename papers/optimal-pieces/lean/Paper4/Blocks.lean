import Paper4.QuaternionRep
import Paper4.Solutions
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.Quaternion

/-!
# Paper 4: blocks of dimension three (Lemma 6)
-/

namespace Paper4

open Quaternion FreeGroup
open scoped RealInnerProductSpace

section Det

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem detOf_mul_self (ρ : E ≃ₗᵢ[ℝ] E) : detOf ρ * detOf ρ = 1 := by
  have h1 : |detOf ρ| = 1 := by
    have h2 := ρ.toLinearIsometry.normDet_eq_one
    rw [LinearMap.normDet_eq_abs_det] at h2
    exact h2
  rw [← abs_mul_abs_self, h1, one_mul]

/-- The determinant as a homomorphism. -/
noncomputable def detHom (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : (E ≃ₗᵢ[ℝ] E) →* ℝ where
  toFun := detOf
  map_one' := detOf_one
  map_mul' := detOf_mul

end Det

namespace RotationData

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The properties of Lemma 6 in the form in which they pass to sums of blocks. The images of `v` under the powers of `b` span the
orthogonal complement of the axis, the norms of the three points increase, and the two rotations are squares of rotations. -/
structure Strong (S : RotationData V) : Prop where
  comm : ∀ x : V, x ≠ 0 → ∀ g h, S.rot g x = x → S.rot h x = x → g * h = h * g
  fix : ∀ (x : V) (j : ℤ), j ≠ 0 → S.rot (of true ^ j) x = x → S.b x = x
  e₁_ne : S.e₁ ≠ 0
  fix_e₁ : S.b S.e₁ = S.e₁
  fix_e₂ : S.b S.e₂ = S.e₂
  perp : ∀ y, S.b y = y → ⟪S.v, y⟫ = 0
  span : (axisOf S.b)ᗮ ≤ shifts S.b S.v
  z₀_ne : S.b S.z₀ ≠ S.z₀
  z₁_ne : S.b S.z₁ ≠ S.z₁
  z₂_ne : S.b S.z₂ ≠ S.z₂
  lt₁ : ‖S.z₀‖ < ‖S.z₁‖
  lt₂ : ‖S.z₁‖ < ‖S.z₂‖
  square : ∀ k, IsSquare (S.rot (of k))

theorem Strong.good {S : RotationData V} (h : S.Strong) : S.Good :=
  ⟨h.comm, h.fix, h.e₁_ne, h.fix_e₁, h.fix_e₂, le_antisymm (shifts_le (mem_axisOf_orthogonal.2 h.perp)) h.span, h.z₀_ne, h.z₁_ne,
    h.z₂_ne, h.lt₁.ne', (h.lt₁.trans h.lt₂).ne', h.lt₂.ne'⟩

/-- If `v` and `b v` are independent vectors in the orthogonal complement of the axis and this space is a plane, then they span it. -/
theorem mem_shifts_of_eq {S : RotationData V} {x : V} (c d : ℝ) (h : x = c • S.v + d • S.b S.v) : x ∈ shifts S.b S.v := by
  rw [h]
  exact add_mem (Submodule.smul_mem _ c (self_mem_shifts _ _))
    (Submodule.smul_mem _ d (apply_mem_shifts (self_mem_shifts _ _)))

/-- The rotations and the two points on the axis are rational. -/
structure RatPart {ι : Type*} [Fintype ι] (S : RotationData (EuclideanSpace ℝ ι)) : Prop where
  rot_mem : ∀ g, ∀ x ∈ ratPoints ι, S.rot g x ∈ ratPoints ι
  e₁_mem : S.e₁ ∈ ratPoints ι
  e₂_mem : S.e₂ ∈ ratPoints ι

theorem Strong.rational {ι : Type*} [Fintype ι] {S : RotationData (EuclideanSpace ℝ ι)} (h : S.Strong)
    (hQ : S.RatPart) : S.Rational := by
  refine ⟨hQ.rot_mem, hQ.e₁_mem, hQ.e₂_mem, fun g => ?_⟩
  have h1 : (detHom (EuclideanSpace ℝ ι)).comp S.rot = 1 := by
    refine FreeGroup.ext_hom _ _ fun k => ?_
    obtain ⟨f, hf⟩ := h.square k
    rw [MonoidHom.comp_apply, hf, _root_.map_mul]
    exact detOf_mul_self f
  exact DFunLike.congr_fun h1 g

/-- If a power of `b` fixes a point, then the power with the absolute value of the exponent fixes it too. -/
theorem fix_natAbs {S : RotationData V} {x : V} {j : ℤ} (h : S.rot (of true ^ j) x = x) : S.rot (of true ^ j.natAbs) x = x := by
  rcases Int.natAbs_eq j with h1 | h1
  · rwa [h1, zpow_natCast] at h
  · rw [h1, zpow_neg, zpow_natCast, _root_.map_inv] at h
    have h2 := congrArg (S.rot (of true ^ j.natAbs)) h
    rw [show S.rot (of true ^ j.natAbs) ((S.rot (of true ^ j.natAbs))⁻¹ x) = x from
      (S.rot (of true ^ j.natAbs)).apply_symm_apply x] at h2
    exact h2.symm

/-! ### The vectors `v`, `z₀`, `z₁` and `z₂` in blocks of dimension three and four -/

/-- In the blocks of dimension three and four there are two orthogonal unit vectors `e ∈ E` and `f` with
`σ e = (-7 e - 24 f) / 25` and `σ f = (24 e - 7 f) / 25`. -/
structure Frame (S : RotationData V) (f : V) : Prop where
  norm_e : ‖S.e₁‖ = 1
  norm_f : ‖f‖ = 1
  inner_ef : ⟪S.e₁, f⟫ = 0
  b_e : S.b S.e₁ = S.e₁
  τ_e : S.τ S.e₁ = (1 / 25 : ℝ) • ((-7 : ℝ) • S.e₁ - (24 : ℝ) • f)
  τ_f : S.τ f = (1 / 25 : ℝ) • ((24 : ℝ) • S.e₁ - (7 : ℝ) • f)
  e₂_eq : S.e₂ = (-7 / 25 : ℝ) • S.e₁

section Frame

variable {S : RotationData V} {f : V} (h : Frame S f)

include h

theorem Frame.v_eq : S.v = (24 / 25 : ℝ) • f := by
  rw [v, h.e₂_eq, h.τ_e]
  module

theorem Frame.z₀_eq : S.z₀ = (24 / 625 : ℝ) • ((24 : ℝ) • S.e₁ + (7 : ℝ) • f) := by
  apply S.τ.injective
  rw [S.τ_z₀, h.v_eq, map_smul, map_add, map_smul, map_smul, h.τ_e, h.τ_f]
  module

theorem Frame.τ_z₁_eq : S.τ S.z₁ = (24 / 625 : ℝ) • ((24 : ℝ) • S.e₁ - (18 : ℝ) • f) := by
  rw [S.τ_z₁, h.v_eq, h.z₀_eq]
  module

theorem Frame.τ_z₂_eq : S.τ S.z₂ = (24 / 625 : ℝ) • ((24 : ℝ) • S.e₁ + (7 : ℝ) • S.b f - (25 : ℝ) • f) := by
  rw [S.τ_z₂, h.v_eq, h.z₀_eq, map_smul, map_add, map_smul, map_smul, h.b_e]
  module

theorem Frame.inner_products : ⟪S.e₁, S.e₁⟫ = 1 ∧ ⟪f, f⟫ = 1 ∧ ⟪f, S.e₁⟫ = 0 ∧ ⟪S.b f, S.b f⟫ = 1 ∧ ⟪S.b f, S.e₁⟫ = 0 ∧
    ⟪S.e₁, S.b f⟫ = 0 := by
  have h1 : ⟪S.b f, S.e₁⟫ = 0 := by
    conv_lhs => rw [← h.b_e]
    rw [LinearIsometryEquiv.inner_map_map, real_inner_comm, h.inner_ef]
  refine ⟨?_, ?_, ?_, ?_, h1, ?_⟩
  · rw [real_inner_self_eq_norm_sq, h.norm_e, one_pow]
  · rw [real_inner_self_eq_norm_sq, h.norm_f, one_pow]
  · rw [real_inner_comm, h.inner_ef]
  · rw [LinearIsometryEquiv.inner_map_map, real_inner_self_eq_norm_sq, h.norm_f, one_pow]
  · rw [real_inner_comm, h1]

/-- **The norms.** Without the factor `(24 / 625)²` their squares are `625`, `900` and `1250 - 350 C` with `C = ⟪b f, f⟫`. -/
theorem Frame.norms : ‖S.z₀‖ ^ 2 = (24 / 625) ^ 2 * 625 ∧ ‖S.z₁‖ ^ 2 = (24 / 625) ^ 2 * 900 ∧
    ‖S.z₂‖ ^ 2 = (24 / 625) ^ 2 * (1250 - 350 * ⟪S.b f, f⟫) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.inner_products
  have h7 := h.inner_ef
  have h8 : ⟪f, S.b f⟫ = ⟪S.b f, f⟫ := real_inner_comm _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [h.z₀_eq, ← real_inner_self_eq_norm_sq]
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, conj_trivial, h1, h2, h3, h7]
    ring
  · rw [← S.τ.norm_map, h.τ_z₁_eq, ← real_inner_self_eq_norm_sq]
    simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, conj_trivial, h1, h2, h3, h7]
    ring
  · rw [← S.τ.norm_map, h.τ_z₂_eq, ← real_inner_self_eq_norm_sq]
    simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      conj_trivial, h1, h2, h3, h4, h5, h6, h7, h8]
    ring

/-- **The components along `f`.** Without the factor `24 / 625` they are `7`, `702 / 25` and `(751 - 49 C) / 25`. -/
theorem Frame.components : ⟪S.z₀, f⟫ = 24 / 625 * 7 ∧ ⟪S.z₁, f⟫ = 24 / 625 * (702 / 25) ∧
    ⟪S.z₂, f⟫ = 24 / 625 * ((751 - 49 * ⟪S.b f, f⟫) / 25) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.inner_products
  have h7 := h.inner_ef
  refine ⟨?_, ?_, ?_⟩
  · rw [h.z₀_eq]
    simp only [inner_smul_left, inner_add_left, conj_trivial, h2, h7]
    ring
  · rw [← S.τ.inner_map_map, h.τ_z₁_eq, h.τ_f]
    simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, conj_trivial, h1, h2, h3, h7]
    ring
  · rw [← S.τ.inner_map_map, h.τ_z₂_eq, h.τ_f]
    simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_add_left, conj_trivial, h1, h2, h3,
      h5, h7]
    ring

/-- **Lemma 6 (iv) for blocks of dimension three and four.** -/
theorem Frame.outside (hperp : ∀ y, S.b y = y → ⟪S.v, y⟫ = 0) (hC : ⟪S.b f, f⟫ < 1) :
    S.b S.z₀ ≠ S.z₀ ∧ S.b S.z₁ ≠ S.z₁ ∧ S.b S.z₂ ≠ S.z₂ ∧ ‖S.z₀‖ < ‖S.z₁‖ ∧ ‖S.z₁‖ < ‖S.z₂‖ := by
  obtain ⟨n0, n1, n2⟩ := h.norms
  obtain ⟨c0, c1, c2⟩ := h.components
  have key : ∀ z, ⟪z, f⟫ ≠ 0 → S.b z ≠ z := fun z hz hb => by
    have h1 := hperp z hb
    rw [h.v_eq, inner_smul_left, conj_trivial, real_inner_comm] at h1
    exact hz ((mul_eq_zero.1 h1).resolve_left (by norm_num))
  refine ⟨key _ ?_, key _ ?_, key _ ?_, ?_, ?_⟩
  · rw [c0]
    norm_num
  · rw [c1]
    norm_num
  · rw [c2]
    refine ne_of_gt ?_
    have : 0 < 751 - 49 * ⟪S.b f, f⟫ := by linarith
    positivity
  · refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [n0, n1]
    norm_num
  · refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [n1, n2]
    linarith

end Frame

end RotationData

section RationalQuaternions

/-- The unit quaternions with rational coordinates. -/
def ratQ : Subgroup unitQ where
  carrier := {q | ∃ p : ℍ[ℚ], qval q = ⟨p.re, p.imI, p.imJ, p.imK⟩}
  one_mem' := ⟨1, by ext <;> simp [qval_one]⟩
  mul_mem' := by
    rintro q q' ⟨p, hp⟩ ⟨p', hp'⟩
    refine ⟨p * p', ?_⟩
    rw [qval_mul, hp, hp']
    ext
    · simp; ring
    · simp; ring
    · simp; ring
    · simp
  inv_mem' := by
    rintro q ⟨p, hp⟩
    refine ⟨star p, ?_⟩
    rw [qval_inv, hp]
    ext <;> simp

theorem genU_mem_ratQ (b : Bool) : genU b ∈ ratQ := by
  refine ⟨(5 : ℚ)⁻¹ • ⟨(letterZ (b, true)).re, (letterZ (b, true)).imI, (letterZ (b, true)).imJ,
    (letterZ (b, true)).imK⟩, ?_⟩
  change (5 : ℝ)⁻¹ • castH ℝ (letterZ (b, true)) = _
  ext <;> simp [castH]

theorem psiU_mem_ratQ (e : Bool → ℕ) (g : FreeGroup Bool) : psiU e g ∈ ratQ := by
  have h : (psiU e).range ≤ ratQ := by
    rw [psiU, FreeGroup.range_lift_eq_closure, Subgroup.closure_le]
    rintro _ ⟨b, rfl⟩
    exact Subgroup.pow_mem _ (genU_mem_ratQ b) _
  exact h ⟨g, rfl⟩

end RationalQuaternions

section Three

/-- The three-dimensional space as the space of purely imaginary quaternions. -/
def emb3 (x : EuclideanSpace ℝ (Fin 3)) : ℍ[ℝ] := ⟨0, x 0, x 1, x 2⟩

theorem emb3_injective : Function.Injective emb3 := by
  intro x y h
  ext i
  fin_cases i
  · exact congrArg QuaternionAlgebra.imI h
  · exact congrArg QuaternionAlgebra.imJ h
  · exact congrArg QuaternionAlgebra.imK h

theorem emb3_add (x y : EuclideanSpace ℝ (Fin 3)) : emb3 (x + y) = emb3 x + emb3 y := by ext <;> simp [emb3]

theorem emb3_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : emb3 (c • x) = c • emb3 x := by ext <;> simp [emb3]

theorem norm_emb3 (x : EuclideanSpace ℝ (Fin 3)) : ‖emb3 x‖ = ‖x‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [sq, ← normSq_eq_norm_mul_self, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, normSq_def']
  simp [emb3]

/-- The map `x ↦ q x q⁻¹` in coordinates. -/
def conj3Fun (q : unitQ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(qval q * emb3 x * star (qval q)).imI, (qval q * emb3 x * star (qval q)).imJ, (qval q * emb3 x * star (qval q)).imK]

theorem emb3_conj3Fun (q : unitQ) (x : EuclideanSpace ℝ (Fin 3)) :
    emb3 (conj3Fun q x) = qval q * emb3 x * star (qval q) := by
  have h : (qval q * emb3 x * star (qval q)).re = 0 := by
    simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_star, imI_star, imJ_star, imK_star, emb3]
    ring
  ext
  · exact h.symm
  · rfl
  · rfl
  · rfl

theorem conj3Fun_mul (p q : unitQ) (x : EuclideanSpace ℝ (Fin 3)) :
    conj3Fun (p * q) x = conj3Fun p (conj3Fun q x) := by
  refine emb3_injective ?_
  rw [emb3_conj3Fun, emb3_conj3Fun, emb3_conj3Fun, qval_mul, star_mul]
  simp only [mul_assoc]

theorem conj3Fun_one (x : EuclideanSpace ℝ (Fin 3)) : conj3Fun 1 x = x := by
  refine emb3_injective ?_
  rw [emb3_conj3Fun, qval_one, star_one, one_mul, mul_one]

/-- The rotation `x ↦ q x q⁻¹`. -/
def conj3 (q : unitQ) : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := conj3Fun q
  invFun := conj3Fun q⁻¹
  map_add' x y := emb3_injective (by
    rw [emb3_add, emb3_conj3Fun, emb3_conj3Fun, emb3_conj3Fun, emb3_add, mul_add, add_mul])
  map_smul' c x := emb3_injective (by
    rw [RingHom.id_apply, emb3_smul, emb3_conj3Fun, emb3_conj3Fun, emb3_smul, mul_smul_comm, smul_mul_assoc])
  left_inv x := by rw [← conj3Fun_mul, inv_mul_cancel, conj3Fun_one]
  right_inv x := by rw [← conj3Fun_mul, mul_inv_cancel, conj3Fun_one]
  norm_map' x := by
    change ‖conj3Fun q x‖ = ‖x‖
    have h1 : ‖qval q‖ = 1 := by
      have h2 := normSq_eq_norm_mul_self (qval q)
      rw [normSq_qval] at h2
      nlinarith [norm_nonneg (qval q)]
    rw [← norm_emb3, emb3_conj3Fun, norm_mul, norm_mul, norm_star, h1, one_mul, mul_one, norm_emb3]

/-- The homomorphism to the rotations. -/
def conj3Hom : unitQ →* (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) where
  toFun := conj3
  map_one' := LinearIsometryEquiv.ext conj3Fun_one
  map_mul' p q := LinearIsometryEquiv.ext (conj3Fun_mul p q)

theorem emb3_conj3Hom (q : unitQ) (x : EuclideanSpace ℝ (Fin 3)) :
    emb3 (conj3Hom q x) = qval q * emb3 x * star (qval q) := emb3_conj3Fun q x

theorem conj3Hom_eq_self {q : unitQ} {x : EuclideanSpace ℝ (Fin 3)} :
    conj3Hom q x = x ↔ qval q * emb3 x = emb3 x * qval q := by
  rw [← emb3_injective.eq_iff, emb3_conj3Hom]
  constructor
  · intro h
    calc qval q * emb3 x = qval q * emb3 x * star (qval q) * qval q := by
          rw [mul_assoc, star_qval_mul, mul_one]
      _ = _ := by rw [h]
  · intro h
    rw [h, mul_assoc, qval_mul_star, mul_one]

theorem emb3_not_real {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) (r : ℝ) : emb3 x ≠ r := by
  intro h
  refine hx (emb3_injective ?_)
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [emb3, imI_coe, imJ_coe, imK_coe] at h1 h2 h3
  ext <;> simp [emb3, h1, h2, h3]

/-- The rotation given by `u ^ N`. It fixes the first coordinate and turns the plane of `j` and `k` through the angle `2 N θ`. -/
theorem conj3Hom_genU_pow (N : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : conj3Hom (genU true ^ N) x =
    !₂[x 0, Real.cos (2 * N * theta) * x 1 - Real.sin (2 * N * theta) * x 2,
      Real.sin (2 * N * theta) * x 1 + Real.cos (2 * N * theta) * x 2] := by
  refine emb3_injective ?_
  have h1 := Real.sin_sq_add_cos_sq (N * theta)
  rw [emb3_conj3Hom, genU_true_pow, mul_assoc (2 : ℝ) N theta, Real.cos_two_mul', Real.sin_two_mul]
  ext
  · simp [emb3]; ring
  · simp [emb3]; linear_combination x 0 * h1
  · simp [emb3]; ring
  · simp [emb3]; ring

/-- **Powers of `u` fix only the axis.** They turn the plane orthogonal to the axis through a nonzero multiple of `θ`. -/
theorem conj3Hom_pow_eq_self {N : ℕ} (hN : 1 ≤ N) {x : EuclideanSpace ℝ (Fin 3)} :
    conj3Hom (genU true ^ N) x = x ↔ x 1 = 0 ∧ x 2 = 0 := by
  rw [conj3Hom_genU_pow]
  constructor
  · intro h
    have h1 := congrFun (congrArg WithLp.ofLp h) 1
    have h2 := congrFun (congrArg WithLp.ofLp h) 2
    simp only [Matrix.cons_val] at h1 h2
    exact plane_fixed (l := 2 * N) (by omega) (by push_cast; exact h1) (by push_cast; exact h2)
  · rintro ⟨h1, h2⟩
    ext i
    fin_cases i <;> simp [h1, h2]

/-- The rotation given by `s`. -/
theorem conj3Hom_genU_false (x : EuclideanSpace ℝ (Fin 3)) : conj3Hom (genU false) x =
    !₂[-7 / 25 * x 0 + 24 / 25 * x 1, -24 / 25 * x 0 - 7 / 25 * x 1, x 2] := by
  refine emb3_injective ?_
  rw [emb3_conj3Hom, qval_genU_false]
  ext
  · simp [emb3]; ring
  · simp [emb3]; ring
  · simp [emb3]; ring
  · simp [emb3]; ring

/-- **A block of dimension three.** Here `b` acts through `u ^ N` and `τ` through `s`. -/
noncomputable def block3 (N : ℕ) : RotationData (EuclideanSpace ℝ (Fin 3)) where
  rot := conj3Hom.comp (psiU fun k => cond k N 1)
  e₁ := !₂[1, 0, 0]
  e₂ := !₂[-7 / 25, 0, 0]

variable {N : ℕ}

theorem block3_τ (x : EuclideanSpace ℝ (Fin 3)) : (block3 N).τ x =
    !₂[-7 / 25 * x 0 + 24 / 25 * x 1, -24 / 25 * x 0 - 7 / 25 * x 1, x 2] := by
  change conj3Hom (psiU (fun k => cond k N 1) (of false)) x = _
  rw [psiU_of, cond_false, pow_one, conj3Hom_genU_false]

/-- The rotation `b` turns the plane of `j` and `k` through the angle `2 N θ`. -/
theorem block3_b (x : EuclideanSpace ℝ (Fin 3)) : (block3 N).b x =
    !₂[x 0, Real.cos (2 * N * theta) * x 1 - Real.sin (2 * N * theta) * x 2,
      Real.sin (2 * N * theta) * x 1 + Real.cos (2 * N * theta) * x 2] := by
  change conj3Hom (psiU (fun k => cond k N 1) (of true)) x = _
  rw [psiU_of]
  exact conj3Hom_genU_pow N x

/-- The vectors `e = i` and `f = j`. -/
theorem block3_frame : (block3 N).Frame !₂[0, 1, 0] := by
  have hb : (block3 N).b (block3 N).e₁ = (block3 N).e₁ := by
    rw [block3_b]
    ext i
    fin_cases i <;> simp [block3]
  refine ⟨?_, ?_, ?_, hb, ?_, ?_, ?_⟩
  · change ‖(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp
  · change ⟪(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)), !₂[0, 1, 0]⟫ = 0
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp
  · rw [block3_τ]
    ext i
    fin_cases i <;> simp [block3] <;> norm_num
  · rw [block3_τ]
    ext i
    fin_cases i <;> simp [block3] <;> norm_num
  · ext i
    fin_cases i <;> simp [block3]

/-- The points orthogonal to the axis. -/
theorem block3_plane {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ (axisOf (block3 N).b)ᗮ) : x 0 = 0 := by
  have h1 := mem_axisOf_orthogonal.1 hx _ block3_frame.b_e
  change ⟪x, !₂[1, 0, 0]⟫ = 0 at h1
  rw [PiLp.inner_apply, Fin.sum_univ_three] at h1
  simpa using h1

/-- On the plane orthogonal to the axis `b + b⁻¹` is multiplication by `2 cos (2 N θ)`. -/
theorem block3_add_symm {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ (axisOf (block3 N).b)ᗮ) :
    (block3 N).b x + (block3 N).b.symm x = (2 * Real.cos (2 * N * theta)) • x := by
  have h0 := block3_plane hx
  have h1 := Real.sin_sq_add_cos_sq (2 * N * theta)
  refine (block3 N).b.injective ?_
  rw [map_add, map_smul, LinearIsometryEquiv.apply_symm_apply, block3_b ((block3 N).b x), block3_b x]
  generalize Real.cos (2 * N * theta) = C at *
  generalize Real.sin (2 * N * theta) = D at *
  ext i
  fin_cases i
  · simp [h0]
  · simp
    linear_combination -x 1 * h1
  · simp
    linear_combination -x 2 * h1

/-- **Lemma 6 for blocks of dimension three.** -/
theorem block3_strong (hN : 1 ≤ N) : (block3 N).Strong := by
  have hD : Real.sin (2 * N * theta) ≠ 0 := fun h => by
    obtain ⟨a, ha⟩ := Real.sin_eq_zero_iff.1 h
    exact int_mul_theta_ne (l := 2 * N) (by omega) a (by push_cast; linarith)
  have hC : Real.cos (2 * N * theta) < 1 := by
    have h1 := Real.sin_sq_add_cos_sq (2 * N * theta)
    have h2 : 0 < Real.sin (2 * N * theta) ^ 2 := by positivity
    nlinarith
  let e : Bool → ℕ := fun k => cond k N 1
  have he : ∀ k, 1 ≤ e k := by
    intro k
    cases k
    · exact le_rfl
    · exact hN
  have hpow : ∀ n : ℕ, (block3 N).rot (of true ^ n) = conj3Hom (genU true ^ (N * n)) := fun n => by
    change conj3Hom (psiU e (of true ^ n)) = _
    rw [_root_.map_pow, psiU_of, pow_mul]
    rfl
  have hfix : ∀ x : EuclideanSpace ℝ (Fin 3), (block3 N).b x = x ↔ x 1 = 0 ∧ x 2 = 0 := by
    intro x
    have h2 := conj3Hom_pow_eq_self hN (x := x)
    rwa [← mul_one N, ← hpow, pow_one] at h2
  have hrot : ∀ g x, (block3 N).rot g x = x ↔ qval (psiU e g) * emb3 x = emb3 x * qval (psiU e g) := fun g x =>
    conj3Hom_eq_self
  have hv : (block3 N).v = !₂[0, 24 / 25, 0] := by
    rw [block3_frame.v_eq]
    ext i
    fin_cases i <;> simp
  have hperp : ∀ y, (block3 N).b y = y → ⟪(block3 N).v, y⟫ = 0 := by
    intro y hy
    obtain ⟨h2, h3⟩ := (hfix y).1 hy
    rw [hv, PiLp.inner_apply, Fin.sum_univ_three]
    simp [h2]
  obtain ⟨o0, o1, o2, l1, l2⟩ := block3_frame.outside hperp (by
    rw [block3_b, PiLp.inner_apply, Fin.sum_univ_three]
    simpa using hC)
  constructor
  · -- cyclic stabilizers
    intro x hx g g' hg hg'
    refine psiU_injective he (qval_injective ?_)
    rw [_root_.map_mul, _root_.map_mul, qval_mul, qval_mul]
    exact comm_of_comm (emb3_not_real hx) ((hrot g x).1 hg).symm ((hrot g' x).1 hg').symm
  · -- powers of `b`
    intro x j hj hx
    have h2 := RotationData.fix_natAbs hx
    rw [hpow] at h2
    exact (hfix x).2 ((conj3Hom_pow_eq_self (Nat.mul_pos hN (Int.natAbs_pos.2 hj))).1 h2)
  · intro h
    have h1 := block3_frame (N := N).norm_e
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  · exact block3_frame.b_e
  · rw [hfix]; simp [block3]
  · exact hperp
  · -- the vectors `v` and `b v` are independent in the plane orthogonal to the axis
    intro x hx
    have h0 := block3_plane hx
    refine RotationData.mem_shifts_of_eq ((x 1 - Real.cos (2 * N * theta) * (x 2 / Real.sin (2 * N * theta))) * (25 / 24))
      (x 2 / Real.sin (2 * N * theta) * (25 / 24)) ?_
    rw [block3_b, hv]
    ext i
    fin_cases i
    · simp [h0]
    · simp; ring
    · simp; field_simp
  · exact o0
  · exact o1
  · exact o2
  · exact l1
  · exact l2
  · intro k
    exact (isSquare_psiU e k).map conj3Hom

/-- Blocks of dimension three are rational. -/
theorem block3_ratPart : (block3 N).RatPart := by
  refine ⟨fun g x hx => ?_, fun i => ?_, fun i => ?_⟩
  · obtain ⟨p, hp⟩ := psiU_mem_ratQ (fun k => cond k N 1) g
    choose y hy using hx
    let y' : ℍ[ℚ] := ⟨0, y 0, y 1, y 2⟩
    have h1 : emb3 (conj3Hom (psiU (fun k => cond k N 1) g) x) =
        ⟨(p * y' * star p).re, (p * y' * star p).imI, (p * y' * star p).imJ, (p * y' * star p).imK⟩ := by
      rw [emb3_conj3Hom, hp]
      ext
      · simp [emb3, y', hy]; ring
      · simp [emb3, y', hy]; ring
      · simp [emb3, y', hy]; ring
      · simp [emb3, y', hy]; ring
    intro i
    fin_cases i
    · exact ⟨_, congrArg QuaternionAlgebra.imI h1⟩
    · exact ⟨_, congrArg QuaternionAlgebra.imJ h1⟩
    · exact ⟨_, congrArg QuaternionAlgebra.imK h1⟩
  · fin_cases i
    · exact ⟨1, by simp [block3]⟩
    · exact ⟨0, by simp [block3]⟩
    · exact ⟨0, by simp [block3]⟩
  · fin_cases i
    · exact ⟨-7 / 25, by simp [block3]⟩
    · exact ⟨0, by simp [block3]⟩
    · exact ⟨0, by simp [block3]⟩

end Three

end Paper4
