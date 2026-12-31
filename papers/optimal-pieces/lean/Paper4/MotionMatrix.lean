import Paper4.RationalMotions
import Mathlib.Algebra.Order.Archimedean.Real.Hom

/-!
# Paper 4: the motions in coordinates (Section 1.2)

The group `G_n` consists of the motions `x ↦ R x + v` with `R ∈ SO_n(ℚ)` and `v ∈ ℚⁿ`. In `Paper4/RationalMotions.lean` it is defined as
the group of all isometries that preserve the orientation and the set of rational points. Here we show that this is the same.
-/

namespace Paper4

open Matrix
open scoped RealInnerProductSpace

variable {n : ℕ}

/-- The matrix of a linear isometry of `ℝⁿ`. -/
noncomputable def matrixOf (ρ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ρ (EuclideanSpace.single j 1) i

theorem apply_eq_sum (ρ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ρ x i = ∑ j, matrixOf ρ i j * x j := by
  have h1 : x = ∑ j, x j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  conv_lhs => rw [h1, map_sum]
  simp only [map_smul, matrixOf, Matrix.of_apply]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]

theorem det_matrixOf (ρ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) : (matrixOf ρ).det = detOf ρ := by
  have h1 : matrixOf ρ = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (ρ.toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
    ext i j
    simp [matrixOf, LinearMap.toMatrix_apply]
  rw [h1, LinearMap.det_toMatrix, detOf]

theorem transpose_mul_matrixOf (ρ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) : (matrixOf ρ)ᵀ * matrixOf ρ = 1 := by
  ext i j
  have h1 := ρ.inner_map_map (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i 1)
  rw [PiLp.inner_apply] at h1
  rw [Matrix.mul_apply, Matrix.one_apply]
  calc ∑ k, (matrixOf ρ)ᵀ i k * matrixOf ρ k j =
      ∑ k, ⟪ρ (EuclideanSpace.single j (1 : ℝ)) k, ρ (EuclideanSpace.single i (1 : ℝ)) k⟫ :=
        Finset.sum_congr rfl fun k _ => by simp [matrixOf]
    _ = _ := by
      rw [h1, EuclideanSpace.inner_single_left]
      simp [eq_comm]

/-- **The group `G_n`.** An isometry of `ℝⁿ` belongs to `G_n` if and only if it has the form `x ↦ R x + v` with a rational matrix `R` of
determinant one, `R Rᵀ = 1`, and a rational vector `v`. -/
theorem mem_ratMotions_iff {s : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)} : s ∈ ratMotions n ↔
    ∃ (R : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ), R * Rᵀ = 1 ∧ R.det = 1 ∧
      ∀ (x : EuclideanSpace ℝ (Fin n)) (i : Fin n), s x i = ∑ j, (R i j : ℝ) * x j + v i := by
  have hinj : Function.Injective fun M : Matrix (Fin n) (Fin n) ℚ => M.map (Rat.castHom ℝ) :=
    Matrix.map_injective (Rat.castHom ℝ).injective
  constructor
  · rintro ⟨h1, h2⟩
    have h0 : s 0 ∈ ratPoints (Fin n) := (h2 0).2 ratPoints_zero
    have h3 : ∀ x ∈ ratPoints (Fin n), orthogonalPart s x ∈ ratPoints (Fin n) := fun x hx => by
      have h4 := ratPoints_sub ((h2 x).2 hx) h0
      rwa [apply_eq s x, add_sub_cancel_right] at h4
    have h4 : ∀ j : Fin n, EuclideanSpace.single j (1 : ℝ) ∈ ratPoints (Fin n) := fun j i =>
      ⟨if i = j then 1 else 0, by by_cases h : i = j <;> simp [h]⟩
    choose R hR using fun i j => h3 _ (h4 j) i
    choose v hv using h0
    have h5 : (Matrix.of R).map (Rat.castHom ℝ) = matrixOf (orthogonalPart s) := by
      ext i j
      simp [matrixOf, hR]
    refine ⟨Matrix.of R, v, ?_, ?_, fun x i => ?_⟩
    · rw [mul_eq_one_comm]
      refine hinj ?_
      change ((Matrix.of R)ᵀ * Matrix.of R).map (Rat.castHom ℝ) = (1 : Matrix (Fin n) (Fin n) ℚ).map (Rat.castHom ℝ)
      rw [Matrix.map_mul, Matrix.transpose_map, h5, transpose_mul_matrixOf, Matrix.map_one _ (map_zero _) (map_one _)]
    · refine (Rat.castHom ℝ).injective ?_
      rw [RingHom.map_det, RingHom.mapMatrix_apply, h5, det_matrixOf, map_one]
      exact h1
    · rw [apply_eq s x, PiLp.add_apply, apply_eq_sum, ← h5, hv i]
      rfl
  · rintro ⟨R, v, h1, h2, h3⟩
    have h0 : ∀ i, s 0 i = v i := fun i => by
      rw [h3]
      simp
    have h4 : ∀ x i, orthogonalPart s x i = ∑ j, (R i j : ℝ) * x j := fun x i => by
      have h5 := h3 x i
      rw [apply_eq s x, PiLp.add_apply, h0] at h5
      exact add_right_cancel h5
    have h5 : R.map (Rat.castHom ℝ) = matrixOf (orthogonalPart s) := by
      ext i j
      rw [matrixOf, Matrix.of_apply, h4]
      simp
    have hdet : detOf (orthogonalPart s) = 1 := by
      have h6 := (RingHom.map_det (Rat.castHom ℝ) R).symm
      rw [RingHom.mapMatrix_apply, h5, det_matrixOf, h2, map_one] at h6
      exact h6
    have hsym : ∀ y i, (orthogonalPart s).symm y i = ∑ j, (R j i : ℝ) * y j := fun y i => by
      have h6 : (orthogonalPart s).symm y = WithLp.toLp 2 fun i => ∑ j, (R j i : ℝ) * y j := by
        rw [LinearIsometryEquiv.symm_apply_eq]
        ext k
        rw [h4]
        change y k = ∑ j, (R k j : ℝ) * ∑ l, (R l j : ℝ) * y l
        have h7 : ∀ l, ∑ j, (R k j : ℝ) * (R l j : ℝ) = if k = l then 1 else 0 := fun l => by
          have h8 := congrFun (congrFun h1 k) l
          rw [Matrix.mul_apply, Matrix.one_apply] at h8
          have h9 : ((∑ j, R k j * Rᵀ j l : ℚ) : ℝ) = ((if k = l then 1 else 0 : ℚ) : ℝ) := by rw [h8]
          split_ifs at h9 ⊢ <;> simpa using h9
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        have h8 : ∀ l, ∑ j, (R k j : ℝ) * ((R l j : ℝ) * y l) = (if k = l then 1 else 0) * y l := fun l => by
          rw [← h7 l, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
        simp [h8]
      rw [h6]
    have hsum : ∀ (c : Fin n → ℚ) (x : EuclideanSpace ℝ (Fin n)), x ∈ ratPoints (Fin n) → ∃ q : ℚ, ∑ j, (c j : ℝ) * x j = q := by
      intro c x hx
      choose q hq using hx
      exact ⟨∑ j, c j * q j, by push_cast; exact Finset.sum_congr rfl fun j _ => by rw [hq]⟩
    exact mem_ratMotions_of_eq (ρ := orthogonalPart s) (v := s 0) (apply_eq s) hdet
      (fun x hx i => by rw [h4]; exact hsum _ x hx) (fun x hx i => by rw [hsym]; exact hsum (fun j => R j i) x hx)
      fun i => ⟨v i, h0 i⟩

end Paper4
