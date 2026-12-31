import Paper4.Blocks

/-!
# Paper 4: rotations of symmetric matrices (Lemma 6)

The space is the space of symmetric real `3 × 3` matrices of trace zero, and a unit quaternion `q` acts by `M ↦ R(q) M R(q)ᵀ`,
where `R(q)` is the rotation of the three-dimensional space given by `q`.
-/

namespace Paper4

open Quaternion FreeGroup Matrix
open scoped RealInnerProductSpace

section Eigenline

/-- **A line of eigenvectors.** A symmetric matrix of trace zero that is not zero has an eigenspace of dimension one. -/
theorem exists_eigenline {M : Matrix (Fin 3) (Fin 3) ℝ} (hs : Mᵀ = M) (ht : M.trace = 0) (h0 : M ≠ 0) :
    ∃ (v : EuclideanSpace ℝ (Fin 3)) (μ : ℝ), v ≠ 0 ∧ M *ᵥ v = μ • v.ofLp ∧
      ∀ w : EuclideanSpace ℝ (Fin 3), M *ᵥ w = μ • w.ofLp → ∃ c : ℝ, w = c • v := by
  have hA : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hs
  -- one of the three eigenvalues is different from the other two
  obtain ⟨i, hi⟩ : ∃ i, ∀ j, j ≠ i → hA.eigenvalues j ≠ hA.eigenvalues i := by
    by_contra hcon
    push Not at hcon
    have h1 : hA.eigenvalues 1 = hA.eigenvalues 0 ∧ hA.eigenvalues 2 = hA.eigenvalues 0 := by
      obtain ⟨a, ha, ha'⟩ := hcon 0
      obtain ⟨b, hb, hb'⟩ := hcon 1
      obtain ⟨c, hc, hc'⟩ := hcon 2
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
    have h2 := hA.trace_eq_sum_eigenvalues
    rw [ht, Fin.sum_univ_three, h1.1, h1.2] at h2
    have h3 : hA.eigenvalues 0 = 0 := by
      simp only [RCLike.ofReal_real_eq_id, id] at h2
      linarith
    refine h0 (hA.eigenvalues_eq_zero_iff.1 ?_)
    ext j
    fin_cases j
    · exact h3
    · exact h1.1.trans h3
    · exact h1.2.trans h3
  refine ⟨hA.eigenvectorBasis i, hA.eigenvalues i, fun h => ?_, hA.mulVec_eigenvectorBasis i, fun w hw => ?_⟩
  · have h1 := hA.eigenvectorBasis.orthonormal.1 i
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  · refine ⟨⟪hA.eigenvectorBasis i, w⟫, ?_⟩
    have h1 : ∀ j, j ≠ i → ⟪hA.eigenvectorBasis j, w⟫ = 0 := by
      intro j hj
      have h2 : ⟪hA.eigenvectorBasis j, WithLp.toLp 2 (M *ᵥ w)⟫ = hA.eigenvalues j * ⟪hA.eigenvectorBasis j, w⟫ := by
        have h3 : ∀ x y : EuclideanSpace ℝ (Fin 3), ⟪x, y⟫ = y.ofLp ⬝ᵥ x.ofLp := fun x y => by
          simp [PiLp.inner_apply, dotProduct]
        rw [h3, h3]
        change (M *ᵥ w) ⬝ᵥ _ = _
        rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hs, hA.mulVec_eigenvectorBasis, smul_dotProduct, dotProduct_comm]
        rfl
      rw [hw, WithLp.toLp_smul, inner_smul_right] at h2
      exact (mul_eq_zero.1 (show (hA.eigenvalues j - hA.eigenvalues i) * ⟪hA.eigenvectorBasis j, w⟫ = 0 by linarith)).resolve_left
        (sub_ne_zero.2 (hi j hj))
    conv_lhs => rw [← hA.eigenvectorBasis.sum_repr' w]
    exact Finset.sum_eq_single i (fun j _ hj => by rw [h1 j hj, zero_smul]) fun h => absurd (Finset.mem_univ i) h

end Eigenline

section RotationMatrix

/-- The matrix of `x ↦ q x q⁻¹`. -/
def rotM (q : ℍ[ℝ]) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2, 2 * (q.imI * q.imJ - q.re * q.imK), 2 * (q.imI * q.imK + q.re * q.imJ);
    2 * (q.imI * q.imJ + q.re * q.imK), q.re ^ 2 - q.imI ^ 2 + q.imJ ^ 2 - q.imK ^ 2, 2 * (q.imJ * q.imK - q.re * q.imI);
    2 * (q.imI * q.imK - q.re * q.imJ), 2 * (q.imJ * q.imK + q.re * q.imI), q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 + q.imK ^ 2]

theorem rotM_mul (p q : ℍ[ℝ]) : rotM (p * q) = rotM p * rotM q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotM, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem rotM_star (q : ℍ[ℝ]) : rotM (star q) = (rotM q)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotM] <;> ring

theorem rotM_one : rotM 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotM]

theorem rotM_mul_transpose (q : unitQ) : rotM (qval q) * (rotM (qval q))ᵀ = 1 := by
  rw [← rotM_star, ← rotM_mul, qval_mul_star, rotM_one]

theorem rotM_transpose_mul (q : unitQ) : (rotM (qval q))ᵀ * rotM (qval q) = 1 := by
  rw [← rotM_star, ← rotM_mul, star_qval_mul, rotM_one]

end RotationMatrix

section Coordinates

/-- The symmetric matrix of trace zero with given coordinates. The basis is orthogonal and all its vectors have the same length. -/
def symM (x : EuclideanSpace ℝ (Fin 5)) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![x 0 - x 2 + x 3 - x 4, x 1 - x 2 - x 3, x 1 + x 2 - x 4;
    x 1 - x 2 - x 3, x 0 + x 2 - x 3 + x 4, x 1 + x 3 + x 4;
    x 1 + x 2 - x 4, x 1 + x 3 + x 4, -2 * x 0]

/-- The coordinates of a symmetric matrix of trace zero. -/
noncomputable def coM (M : Matrix (Fin 3) (Fin 3) ℝ) : EuclideanSpace ℝ (Fin 5) :=
  !₂[-M 2 2 / 2, (M 0 1 + M 0 2 + M 1 2) / 3, (-2 * M 0 1 + 2 * M 0 2 - M 0 0 + M 1 1) / 6,
    (-2 * M 0 1 + 2 * M 1 2 + M 0 0 - M 1 1) / 6, (-2 * M 0 2 + 2 * M 1 2 - M 0 0 + M 1 1) / 6]

theorem coM_symM (x : EuclideanSpace ℝ (Fin 5)) : coM (symM x) = x := by
  ext i
  fin_cases i <;> simp [coM, symM] <;> ring

theorem symM_injective : Function.Injective symM := Function.LeftInverse.injective coM_symM

theorem symM_transpose (x : EuclideanSpace ℝ (Fin 5)) : (symM x)ᵀ = symM x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symM]

theorem symM_trace (x : EuclideanSpace ℝ (Fin 5)) : (symM x).trace = 0 := by
  rw [Matrix.trace, Fin.sum_univ_three]
  simp [symM]
  ring

theorem symM_coM {M : Matrix (Fin 3) (Fin 3) ℝ} (hs : Mᵀ = M) (ht : M.trace = 0) : symM (coM M) = M := by
  have s01 : M 1 0 = M 0 1 := congrFun (congrFun hs 0) 1
  have s02 : M 2 0 = M 0 2 := congrFun (congrFun hs 0) 2
  have s12 : M 2 1 = M 1 2 := congrFun (congrFun hs 1) 2
  rw [Matrix.trace, Fin.sum_univ_three] at ht
  simp only [Matrix.diag_apply] at ht
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symM, coM] <;> linarith

theorem symM_add (x y : EuclideanSpace ℝ (Fin 5)) : symM (x + y) = symM x + symM y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symM] <;> ring

theorem symM_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 5)) : symM (c • x) = c • symM x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symM] <;> ring

theorem symM_neg (x : EuclideanSpace ℝ (Fin 5)) : symM (-x) = -symM x := by
  rw [← neg_one_smul ℝ, symM_smul, neg_one_smul]

theorem symM_sub (x y : EuclideanSpace ℝ (Fin 5)) : symM (x - y) = symM x - symM y := by
  rw [sub_eq_add_neg, symM_add, symM_neg, sub_eq_add_neg]

theorem trace_symM_mul (x y : EuclideanSpace ℝ (Fin 5)) : (symM x * symM y).trace = 6 * ⟪x, y⟫ := by
  rw [PiLp.inner_apply, Fin.sum_univ_five, Matrix.trace, Fin.sum_univ_three]
  simp [symM]
  ring

theorem trace_symM_sq (x : EuclideanSpace ℝ (Fin 5)) : (symM x * symM x).trace = 6 * ‖x‖ ^ 2 := by
  rw [trace_symM_mul, real_inner_self_eq_norm_sq]

end Coordinates

section Action

/-- The map `M ↦ R(q) M R(q)ᵀ` in coordinates. -/
noncomputable def conj5Fun (q : unitQ) (x : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  coM (rotM (qval q) * symM x * (rotM (qval q))ᵀ)

theorem symM_conj5Fun (q : unitQ) (x : EuclideanSpace ℝ (Fin 5)) :
    symM (conj5Fun q x) = rotM (qval q) * symM x * (rotM (qval q))ᵀ := by
  refine symM_coM ?_ ?_
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, symM_transpose, Matrix.mul_assoc]
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, rotM_transpose_mul, Matrix.one_mul, symM_trace]

theorem conj5Fun_mul (p q : unitQ) (x : EuclideanSpace ℝ (Fin 5)) :
    conj5Fun (p * q) x = conj5Fun p (conj5Fun q x) := by
  refine symM_injective ?_
  rw [symM_conj5Fun, symM_conj5Fun, symM_conj5Fun, qval_mul, rotM_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

theorem conj5Fun_one (x : EuclideanSpace ℝ (Fin 5)) : conj5Fun 1 x = x := by
  refine symM_injective ?_
  rw [symM_conj5Fun, qval_one, rotM_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- The rotation of the five-dimensional space given by a unit quaternion. -/
noncomputable def conj5 (q : unitQ) : EuclideanSpace ℝ (Fin 5) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 5) where
  toFun := conj5Fun q
  invFun := conj5Fun q⁻¹
  map_add' x y := symM_injective (by
    rw [symM_add, symM_conj5Fun, symM_conj5Fun, symM_conj5Fun, symM_add, Matrix.mul_add, Matrix.add_mul])
  map_smul' c x := symM_injective (by
    rw [RingHom.id_apply, symM_smul, symM_conj5Fun, symM_conj5Fun, symM_smul, Matrix.mul_smul, Matrix.smul_mul])
  left_inv x := by rw [← conj5Fun_mul, inv_mul_cancel, conj5Fun_one]
  right_inv x := by rw [← conj5Fun_mul, mul_inv_cancel, conj5Fun_one]
  norm_map' x := by
    change ‖conj5Fun q x‖ = ‖x‖
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    have h1 : (symM (conj5Fun q x) * symM (conj5Fun q x)).trace = (symM x * symM x).trace := by
      rw [symM_conj5Fun]
      calc (rotM (qval q) * symM x * (rotM (qval q))ᵀ * (rotM (qval q) * symM x * (rotM (qval q))ᵀ)).trace =
          (rotM (qval q) * (symM x * ((rotM (qval q))ᵀ * rotM (qval q)) * symM x * (rotM (qval q))ᵀ)).trace := by
            simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [rotM_transpose_mul, Matrix.mul_one, Matrix.trace_mul_comm, Matrix.mul_assoc, rotM_transpose_mul,
              Matrix.mul_one]
    rw [trace_symM_sq, trace_symM_sq] at h1
    linarith

/-- The homomorphism to the rotations of the five-dimensional space. -/
noncomputable def conj5Hom : unitQ →* (EuclideanSpace ℝ (Fin 5) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 5)) where
  toFun := conj5
  map_one' := LinearIsometryEquiv.ext conj5Fun_one
  map_mul' p q := LinearIsometryEquiv.ext (conj5Fun_mul p q)

theorem symM_conj5Hom (q : unitQ) (x : EuclideanSpace ℝ (Fin 5)) :
    symM (conj5Hom q x) = rotM (qval q) * symM x * (rotM (qval q))ᵀ := symM_conj5Fun q x

theorem symM_conj5Hom_symm (q : unitQ) (x : EuclideanSpace ℝ (Fin 5)) :
    symM ((conj5Hom q).symm x) = (rotM (qval q))ᵀ * symM x * rotM (qval q) := by
  have h : symM ((conj5Hom q).symm x) = rotM (qval q⁻¹) * symM x * (rotM (qval q⁻¹))ᵀ := symM_conj5Fun q⁻¹ x
  rw [h, qval_inv, rotM_star, Matrix.transpose_transpose]

/-- A matrix is fixed by a rotation if and only if it commutes with it. -/
theorem conj5Hom_eq_self {q : unitQ} {x : EuclideanSpace ℝ (Fin 5)} :
    conj5Hom q x = x ↔ symM x * rotM (qval q) = rotM (qval q) * symM x := by
  rw [← symM_injective.eq_iff, symM_conj5Hom]
  constructor
  · intro h
    calc symM x * rotM (qval q) = rotM (qval q) * symM x * (rotM (qval q))ᵀ * rotM (qval q) := by rw [h]
      _ = _ := by rw [Matrix.mul_assoc _ _ (rotM (qval q)), rotM_transpose_mul, Matrix.mul_one]
  · intro h
    rw [← h, Matrix.mul_assoc, rotM_mul_transpose, Matrix.mul_one]

/-- The rotation of the three-dimensional space given by `u ^ N`. -/
theorem rotM_genU_pow (N : ℕ) : rotM (qval (genU true ^ N)) = !![1, 0, 0; 0, Real.cos (2 * N * theta), -Real.sin (2 * N * theta);
    0, Real.sin (2 * N * theta), Real.cos (2 * N * theta)] := by
  have h1 := Real.sin_sq_add_cos_sq (N * theta)
  rw [genU_true_pow, mul_assoc (2 : ℝ) N theta, Real.cos_two_mul', Real.sin_two_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotM] <;> linarith

/-- **The two planes.** The rotation given by `u ^ N` turns the plane of the entries `(1, 2)` and `(1, 3)` through the angle `2 N θ`. It
turns the plane of the entry `(2, 3)` and of the difference of the last two diagonal entries through the angle `4 N θ`. -/
theorem symM_conj5Hom_genU_pow (N : ℕ) (x : EuclideanSpace ℝ (Fin 5)) :
    (symM (conj5Hom (genU true ^ N) x) 0 1 = Real.cos (2 * N * theta) * symM x 0 1 - Real.sin (2 * N * theta) * symM x 0 2 ∧
      symM (conj5Hom (genU true ^ N) x) 0 2 = Real.sin (2 * N * theta) * symM x 0 1 + Real.cos (2 * N * theta) * symM x 0 2) ∧
    (symM (conj5Hom (genU true ^ N) x) 1 1 - symM (conj5Hom (genU true ^ N) x) 2 2) / 2 =
        Real.cos (4 * N * theta) * ((symM x 1 1 - symM x 2 2) / 2) - Real.sin (4 * N * theta) * symM x 1 2 ∧
      symM (conj5Hom (genU true ^ N) x) 1 2 =
        Real.sin (4 * N * theta) * ((symM x 1 1 - symM x 2 2) / 2) + Real.cos (4 * N * theta) * symM x 1 2 := by
  have hs := symM_transpose x
  have s01 : symM x 1 0 = symM x 0 1 := congrFun (congrFun hs 0) 1
  have s02 : symM x 2 0 = symM x 0 2 := congrFun (congrFun hs 0) 2
  have s12 : symM x 2 1 = symM x 1 2 := congrFun (congrFun hs 1) 2
  rw [symM_conj5Hom, rotM_genU_pow, show 4 * (N : ℝ) * theta = 2 * (2 * N * theta) by ring, Real.cos_two_mul' (2 * N * theta),
    Real.sin_two_mul (2 * N * theta)]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [Matrix.mul_apply, Fin.sum_univ_three] <;> simp [s12] <;> ring

/-- **Powers of `u` fix only the multiples of `diag (2, -1, -1)`.** They turn each of the two planes orthogonal to this matrix through a
nonzero multiple of `θ`. -/
theorem conj5Hom_pow_eq_self {N : ℕ} (hN : 1 ≤ N) {x : EuclideanSpace ℝ (Fin 5)} : conj5Hom (genU true ^ N) x = x ↔
    symM x 0 1 = 0 ∧ symM x 0 2 = 0 ∧ symM x 1 2 = 0 ∧ symM x 1 1 = symM x 2 2 := by
  constructor
  · intro h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := symM_conj5Hom_genU_pow N x
    rw [h] at h1 h2 h3 h4
    obtain ⟨h5, h6⟩ := plane_fixed (l := 2 * N) (by omega) (by push_cast; exact h1.symm) (by push_cast; exact h2.symm)
    obtain ⟨h7, h8⟩ := plane_fixed (l := 4 * N) (by omega) (by push_cast; exact h3.symm) (by push_cast; exact h4.symm)
    exact ⟨h5, h6, h8, by linarith⟩
  · rintro ⟨h2, h3, h4, h5⟩
    have hs := symM_transpose x
    have s01 : symM x 1 0 = symM x 0 1 := congrFun (congrFun hs 0) 1
    have s02 : symM x 2 0 = symM x 0 2 := congrFun (congrFun hs 0) 2
    have s12 : symM x 2 1 = symM x 1 2 := congrFun (congrFun hs 1) 2
    rw [conj5Hom_eq_self, rotM_genU_pow]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, h2, h3, h4, h5, s01, s02, s12] <;> ring

/-- The rotation given by a quaternion, as a matrix. -/
theorem rotM_mulVec (q : unitQ) (v : EuclideanSpace ℝ (Fin 3)) : rotM (qval q) *ᵥ v = (conj3Hom q v).ofLp := by
  have h := emb3_conj3Hom q v
  have e0 := congrArg QuaternionAlgebra.imI h
  have e1 := congrArg QuaternionAlgebra.imJ h
  have e2 := congrArg QuaternionAlgebra.imK h
  simp [emb3] at e0 e1 e2
  ext i
  fin_cases i
  · change _ = (conj3Hom q v) 0
    rw [e0]
    simp [rotM, mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · change _ = (conj3Hom q v) 1
    rw [e1]
    simp [rotM, mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · change _ = (conj3Hom q v) 2
    rw [e2]
    simp [rotM, mulVec, dotProduct, Fin.sum_univ_three]
    ring

/-- **Stabilizers in the space of dimension five.** All rotations that fix a given matrix, except those through the angle `π`, fix
the same nonzero vector of the three-dimensional space. -/
theorem exists_common_axis {x : EuclideanSpace ℝ (Fin 5)} (hx : x ≠ 0) : ∃ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 ∧
    ∀ q : unitQ, (qval q).re ≠ 0 → conj5Hom q x = x → conj3Hom q v = v := by
  have h0 : symM x ≠ 0 := fun h => hx (symM_injective (by
    rw [h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [symM]))
  obtain ⟨v, μ, hv, h1, h2⟩ := exists_eigenline (symM_transpose x) (symM_trace x) h0
  refine ⟨v, hv, fun q hq h3 => ?_⟩
  -- the rotation maps the line of eigenvectors to itself
  have h4 : symM x * rotM (qval q) = rotM (qval q) * symM x := by
    have h5 := symM_conj5Hom q x
    rw [h3] at h5
    calc symM x * rotM (qval q) = rotM (qval q) * symM x * (rotM (qval q))ᵀ * rotM (qval q) := by rw [← h5]
      _ = _ := by rw [Matrix.mul_assoc _ _ (rotM (qval q)), rotM_transpose_mul, Matrix.mul_one]
  obtain ⟨c, h5⟩ := h2 (conj3Hom q v) (by
    rw [← rotM_mulVec, mulVec_mulVec, h4, ← mulVec_mulVec, h1, mulVec_smul])
  -- it acts on it as `1` or `-1`
  have h6 : |c| = 1 := by
    have h7 := (conj3Hom q).norm_map v
    rw [h5, norm_smul, Real.norm_eq_abs] at h7
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 hv) (h7.trans (one_mul _).symm)
  rcases (abs_eq zero_le_one).1 h6 with rfl | rfl
  · rw [h5, one_smul]
  · -- the second case is a rotation through the angle `π`
    exfalso
    have h7 : qval q * emb3 v = -(emb3 v * qval q) := by
      have h8 := emb3_conj3Hom q v
      rw [h5, emb3_smul, neg_one_smul] at h8
      calc qval q * emb3 v = qval q * emb3 v * star (qval q) * qval q := by rw [mul_assoc _ (star _), star_qval_mul, mul_one]
        _ = _ := by rw [← h8, neg_mul]
    have e0 := congrArg QuaternionAlgebra.imI h7
    have e1 := congrArg QuaternionAlgebra.imJ h7
    have e2 := congrArg QuaternionAlgebra.imK h7
    simp [emb3] at e0 e1 e2
    refine hv ?_
    ext i
    fin_cases i
    · exact (mul_eq_zero.1 (show (qval q).re * v 0 = 0 by linarith)).resolve_left hq
    · exact (mul_eq_zero.1 (show (qval q).re * v 1 = 0 by linarith)).resolve_left hq
    · exact (mul_eq_zero.1 (show (qval q).re * v 2 = 0 by linarith)).resolve_left hq

end Action

end Paper4
