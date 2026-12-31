import Paper4.SymmetricMatrices
import Paper4.BlockSum

/-!
# Paper 4: a block of dimension five (Lemma 6)
-/

namespace Paper4

open Quaternion FreeGroup Matrix
open scoped RealInnerProductSpace

/-- The images of the elements of the free group have nonzero real part. -/
theorem psiU_re_ne_zero {e : Bool → ℕ} (he : ∀ b, 1 ≤ e b) (g : FreeGroup Bool) : (qval (psiU e g)).re ≠ 0 := by
  intro h
  by_cases hg : g = 1
  · rw [hg, _root_.map_one, qval_one] at h
    simp at h
  · have h1 : g * g ≠ 1 := by
      intro h1
      rw [← sq] at h1
      exact hg ((pow_eq_one_iff_left two_ne_zero).1 h1)
    refine psiU_not_real he h1 (-1) ?_
    have h2 := normSq_qval (psiU e g)
    rw [normSq_def', h] at h2
    rw [_root_.map_mul, qval_mul]
    ext
    · simp [h]; linarith
    · simp [h]; ring
    · simp [h]; ring
    · simp [h]; ring

/-- **A block of dimension five.** Here `b` acts through `u²` and `τ` through `s`. -/
noncomputable def block5 : RotationData (EuclideanSpace ℝ (Fin 5)) where
  rot := conj5Hom.comp (psiU fun k => cond k 2 1)
  e₁ := !₂[1 / 2, 0, -1 / 2, 1 / 2, -1 / 2]
  e₂ := (-239 / 625 : ℝ) • !₂[1 / 2, 0, -1 / 2, 1 / 2, -1 / 2]

theorem exponents5 (k : Bool) : 1 ≤ cond k 2 1 := by
  cases k
  · exact le_rfl
  · exact one_le_two

theorem qval_u_sq : qval (genU true ^ 2) = ⟨-7 / 25, -24 / 25, 0, 0⟩ := by
  rw [sq, qval_mul, qval_genU_true]
  ext
  · simp; norm_num
  · simp; norm_num
  · simp
  · simp

/-- The rotation `R(u²)`. -/
theorem rotM_b : rotM (qval (genU true ^ 2)) = !![1, 0, 0; 0, -527 / 625, -336 / 625; 0, 336 / 625, -527 / 625] := by
  rw [qval_u_sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotM] <;> norm_num

/-- The rotation `R(s)`. -/
theorem rotM_τ : rotM (qval (genU false)) = !![-7 / 25, 24 / 25, 0; -24 / 25, -7 / 25, 0; 0, 0, 1] := by
  rw [qval_genU_false]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotM] <;> norm_num

theorem rotM_b_transpose : (rotM (qval (genU true ^ 2)))ᵀ =
    !![1, 0, 0; 0, -527 / 625, 336 / 625; 0, -336 / 625, -527 / 625] := by
  rw [rotM_b]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem rotM_τ_transpose : (rotM (qval (genU false)))ᵀ =
    !![-7 / 25, -24 / 25, 0; 24 / 25, -7 / 25, 0; 0, 0, 1] := by
  rw [rotM_τ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem symM_block5_b (x : EuclideanSpace ℝ (Fin 5)) : symM (block5.b x) =
    !![1, 0, 0; 0, -527 / 625, -336 / 625; 0, 336 / 625, -527 / 625] * symM x *
      !![1, 0, 0; 0, -527 / 625, 336 / 625; 0, -336 / 625, -527 / 625] := by
  have h : block5.b x = conj5Hom (genU true ^ 2) x := by
    change conj5Hom (psiU (fun k => cond k 2 1) (of true)) x = _
    rw [psiU_of, cond_true]
  rw [h, symM_conj5Hom, rotM_b_transpose, rotM_b]

theorem symM_block5_b_symm (x : EuclideanSpace ℝ (Fin 5)) : symM (block5.b.symm x) =
    !![1, 0, 0; 0, -527 / 625, 336 / 625; 0, -336 / 625, -527 / 625] * symM x *
      !![1, 0, 0; 0, -527 / 625, -336 / 625; 0, 336 / 625, -527 / 625] := by
  have h : block5.b = conj5Hom (genU true ^ 2) := by
    change conj5Hom (psiU (fun k => cond k 2 1) (of true)) = _
    rw [psiU_of, cond_true]
  rw [h, symM_conj5Hom_symm, rotM_b_transpose, rotM_b]

theorem symM_block5_τ (x : EuclideanSpace ℝ (Fin 5)) : symM (block5.τ x) =
    !![-7 / 25, 24 / 25, 0; -24 / 25, -7 / 25, 0; 0, 0, 1] * symM x *
      !![-7 / 25, -24 / 25, 0; 24 / 25, -7 / 25, 0; 0, 0, 1] := by
  have h : block5.τ x = conj5Hom (genU false) x := by
    change conj5Hom (psiU (fun k => cond k 2 1) (of false)) x = _
    rw [psiU_of, cond_false, pow_one]
  rw [h, symM_conj5Hom, rotM_τ_transpose, rotM_τ]

theorem symM_block5_τ_symm (x : EuclideanSpace ℝ (Fin 5)) : symM (block5.τ.symm x) =
    !![-7 / 25, -24 / 25, 0; 24 / 25, -7 / 25, 0; 0, 0, 1] * symM x *
      !![-7 / 25, 24 / 25, 0; -24 / 25, -7 / 25, 0; 0, 0, 1] := by
  have h : block5.τ = conj5Hom (genU false) := by
    change conj5Hom (psiU (fun k => cond k 2 1) (of false)) = _
    rw [psiU_of, cond_false, pow_one]
  rw [h, symM_conj5Hom_symm, rotM_τ_transpose, rotM_τ]

theorem symM_block5_e₁ : symM block5.e₁ = !![2, 0, 0; 0, -1, 0; 0, 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symM, block5] <;> norm_num

theorem symM_block5_e₂ : symM block5.e₂ = (-239 / 625 : ℝ) • !![2, 0, 0; 0, -1, 0; 0, 0, -1] := by
  rw [← symM_block5_e₁, ← symM_smul]
  rfl

/-- The matrix of `σ e`. -/
theorem symM_block5_τ_e₁ : symM (block5.τ block5.e₁) = (1 / 625 : ℝ) • !![-478, 504, 0; 504, 1103, 0; 0, 0, -625] := by
  rw [symM_block5_τ, symM_block5_e₁]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

theorem symM_block5_v : symM block5.v = !![0, -504 / 625, 0; -504 / 625, -864 / 625, 0; 0, 0, 864 / 625] := by
  rw [RotationData.v, symM_sub, symM_block5_τ, symM_block5_e₁, symM_block5_e₂]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

theorem symM_block5_z₀ : symM block5.z₀ = !![667008 / 390625, -120456 / 390625, 0;
    -120456 / 390625, -127008 / 390625, 0; 0, 0, -864 / 625] := by
  rw [RotationData.z₀, symM_neg, symM_block5_τ_symm, symM_block5_v]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

theorem symM_block5_b_z₀ : symM (block5.b block5.z₀) = !![667008 / 390625, 63480312 / 244140625, -40473216 / 244140625;
    63480312 / 244140625, -96237644832 / 152587890625, -73129319424 / 152587890625;
    -40473216 / 244140625, -73129319424 / 152587890625, -164312355168 / 152587890625] := by
  rw [symM_block5_b, symM_block5_z₀]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_three] <;> simp <;> norm_num

/-- The matrix of `σ z₁`. -/
theorem symM_block5_τ_z₁ : symM (block5.τ block5.z₁) =
    (72 / 390625 : ℝ) • !![9264, 2702, 0; 2702, 5736, 0; 0, 0, -15000] := by
  rw [block5.τ_z₁, symM_sub, symM_block5_z₀, symM_block5_v]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- The powers of `b` are given by powers of `u²`. -/
theorem block5_rot_pow (n : ℕ) : block5.rot (of true ^ n) = conj5Hom (genU true ^ (2 * n)) := by
  change conj5Hom (psiU (fun k => cond k 2 1) (of true ^ n)) = _
  rw [_root_.map_pow, psiU_of, pow_mul]
  rfl

/-- The matrices fixed by `b`. -/
theorem block5_b_eq {x : EuclideanSpace ℝ (Fin 5)} : block5.b x = x ↔
    symM x 0 1 = 0 ∧ symM x 0 2 = 0 ∧ symM x 1 2 = 0 ∧ symM x 1 1 = symM x 2 2 := by
  have h := block5_rot_pow 1
  rw [pow_one, mul_one] at h
  change block5.rot (of true) x = x ↔ _
  rw [h]
  exact conj5Hom_pow_eq_self one_le_two

/-- The matrices fixed by `b` are the multiples of `e`. -/
theorem block5_axis {x : EuclideanSpace ℝ (Fin 5)} (h : block5.b x = x) : ∃ c : ℝ, x = c • block5.e₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := block5_b_eq.1 h
  have hs := symM_transpose x
  have s01 : symM x 1 0 = symM x 0 1 := congrFun (congrFun hs 0) 1
  have s02 : symM x 2 0 = symM x 0 2 := congrFun (congrFun hs 0) 2
  have s12 : symM x 2 1 = symM x 1 2 := congrFun (congrFun hs 1) 2
  have ht := symM_trace x
  rw [Matrix.trace, Fin.sum_univ_three] at ht
  simp only [Matrix.diag_apply] at ht
  refine ⟨symM x 0 0 / 2, symM_injective ?_⟩
  rw [symM_smul, symM_block5_e₁]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, s01, s02, s12] <;> linarith

/-- The matrices orthogonal to the axis have the entry `0` in the position `(1, 1)`. -/
theorem symM_of_orthogonal {x : EuclideanSpace ℝ (Fin 5)} (hx : x ∈ (axisOf block5.b)ᗮ) : symM x 0 0 = 0 := by
  have h1 := mem_axisOf_orthogonal.1 hx block5.e₁ (by rw [block5_b_eq, symM_block5_e₁]; simp)
  have h2 := trace_symM_mul x block5.e₁
  have h3 := symM_trace x
  rw [h1, mul_zero, symM_block5_e₁, Matrix.trace, Fin.sum_univ_three] at h2
  rw [Matrix.trace, Fin.sum_univ_three] at h3
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three] at h2 h3
  simp at h2
  linarith

/-- **The vectors `b ^ j v` span the orthogonal complement of the axis.** The vector `v` has a nonzero component in each of the two planes. On
the first plane `b + b⁻¹` is multiplication by `2 cos 4θ`, and on the second one by the different number `2 cos 8θ`. So the span contains
the component of `v` in the first plane, and then also the one in the second plane. -/
theorem block5_span : (axisOf block5.b)ᗮ ≤ shifts block5.b block5.v := by
  intro x hx
  have hv := self_mem_shifts block5.b block5.v
  -- the component in the first plane
  set v₁ := (-390625 / 988416 : ℝ) • (block5.b block5.v + block5.b.symm block5.v - (2 * (164833 / 390625) : ℝ) • block5.v) with hv₁
  have h1 : v₁ ∈ shifts block5.b block5.v := Submodule.smul_mem _ _
    (sub_mem (add_mem (apply_mem_shifts hv) (symm_apply_mem_shifts hv)) (Submodule.smul_mem _ _ hv))
  have m1 : symM v₁ = !![0, -504 / 625, 0; -504 / 625, 0, 0; 0, 0, 0] := by
    rw [hv₁, symM_smul, symM_sub, symM_add, symM_smul, symM_block5_b, symM_block5_b_symm, symM_block5_v]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have m2 : symM (block5.b v₁) = !![0, 265608 / 390625, -169344 / 390625; 265608 / 390625, 0, 0; -169344 / 390625, 0, 0] := by
    rw [symM_block5_b, m1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_three] <;> simp <;> norm_num
  -- the component in the second plane
  have m3 : symM (block5.v - v₁) = !![0, 0, 0; 0, -864 / 625, 0; 0, 0, 864 / 625] := by
    rw [symM_sub, m1, symM_block5_v]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have m4 : symM (block5.b (block5.v - v₁)) = !![0, 0, 0; 0, -142415712 / 244140625, 305980416 / 244140625;
      0, 305980416 / 244140625, 142415712 / 244140625] := by
    rw [symM_block5_b, m3]
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_three] <;> simp <;> norm_num
  -- the four vectors span the orthogonal complement of the axis
  clear_value v₁
  have h2 := symM_of_orthogonal hx
  have hs := symM_transpose x
  have s01 : symM x 1 0 = symM x 0 1 := congrFun (congrFun hs 0) 1
  have s02 : symM x 2 0 = symM x 0 2 := congrFun (congrFun hs 0) 2
  have s12 : symM x 2 1 = symM x 1 2 := congrFun (congrFun hs 1) 2
  have ht := symM_trace x
  rw [Matrix.trace, Fin.sum_univ_three] at ht
  simp only [Matrix.diag_apply] at ht
  have key : x = (-625 / 504 * (symM x 0 1 + 265608 / 169344 * symM x 0 2)) • v₁ + (-390625 / 169344 * symM x 0 2) • block5.b v₁ +
      ((625 / 864 * (symM x 2 2 - 142415712 / 305980416 * symM x 1 2)) • (block5.v - v₁) +
        (244140625 / 305980416 * symM x 1 2) • block5.b (block5.v - v₁)) := by
    refine symM_injective ?_
    rw [symM_add, symM_add, symM_add, symM_smul, symM_smul, symM_smul, symM_smul, m1, m2, m3, m4]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h2, s01, s02, s12] <;> linarith
  rw [key]
  have h3 := sub_mem hv h1
  exact add_mem (add_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ (apply_mem_shifts h1)))
    (add_mem (Submodule.smul_mem _ _ h3) (Submodule.smul_mem _ _ (apply_mem_shifts h3)))

/-- **The norms** of `z₀`, `z₁` and `z₂`, compared with the norm of `v`. -/
theorem block5_norms : ‖block5.z₀‖ ^ 2 = ‖block5.v‖ ^ 2 ∧ ‖block5.z₁‖ ^ 2 = 57332 / 24125 * ‖block5.v‖ ^ 2 ∧
    ‖block5.z₂‖ ^ 2 = 113298687556 / 47119140625 * ‖block5.v‖ ^ 2 ∧ ‖block5.v‖ ^ 2 = 333504 / 390625 := by
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin 5), ‖x‖ ^ 2 = (symM x * symM x).trace / 6 := fun x => by
    rw [trace_symM_sq]; ring
  have nv : ‖block5.v‖ ^ 2 = 333504 / 390625 := by
    rw [hnorm, symM_block5_v, Matrix.trace, Fin.sum_univ_three]
    simp
    norm_num
  refine ⟨?_, ?_, ?_, nv⟩
  · rw [RotationData.z₀, norm_neg, LinearIsometryEquiv.norm_map]
  · rw [nv, RotationData.z₁, LinearIsometryEquiv.norm_map, hnorm, symM_sub, symM_block5_z₀, symM_block5_v, Matrix.trace,
      Fin.sum_univ_three]
    simp
    norm_num
  · rw [nv, RotationData.z₂, LinearIsometryEquiv.norm_map, hnorm, symM_sub, symM_block5_b_z₀, symM_block5_v, Matrix.trace,
      Fin.sum_univ_three]
    simp
    norm_num

/-- **Lemma 6 for the block of dimension five.** -/
theorem block5_strong : block5.Strong := by
  have hperp : ∀ y, block5.b y = y → ⟪block5.v, y⟫ = 0 := by
    intro y hy
    obtain ⟨h1, h2, h3, h4⟩ := block5_b_eq.1 hy
    have h5 := trace_symM_mul block5.v y
    rw [symM_block5_v, Matrix.trace, Fin.sum_univ_three] at h5
    have s01 : symM y 1 0 = symM y 0 1 := congrFun (congrFun (symM_transpose y) 0) 1
    simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three] at h5
    simp [s01, h1, h4] at h5
    linarith
  obtain ⟨n0, n1, n2, nv⟩ := block5_norms
  -- a point on the axis is a multiple of `e`, so its image under `σ` is a multiple of `σ e`
  have hout : ∀ z, (∀ c : ℝ, symM (block5.τ z) ≠ c • symM (block5.τ block5.e₁)) → block5.b z ≠ z := by
    intro z hz hb
    obtain ⟨c, rfl⟩ := block5_axis hb
    exact hz c (by rw [map_smul, symM_smul])
  constructor
  · -- cyclic stabilizers
    intro x hx g h hg hh
    obtain ⟨v, hv, h1⟩ := exists_common_axis hx
    exact (block3_strong (N := 2) one_le_two).comm v hv g h (h1 _ (psiU_re_ne_zero exponents5 g) hg)
      (h1 _ (psiU_re_ne_zero exponents5 h) hh)
  · -- powers of `b`
    intro x j hj hx
    have h2 := RotationData.fix_natAbs hx
    rw [block5_rot_pow] at h2
    exact block5_b_eq.2 ((conj5Hom_pow_eq_self (by have := Int.natAbs_pos.2 hj; omega)).1 h2)
  · intro h
    have h1 := symM_block5_e₁
    rw [h] at h1
    have h2 := congrFun (congrFun h1 0) 0
    simp [symM] at h2
  · rw [block5_b_eq, symM_block5_e₁]; simp
  · rw [block5_b_eq, symM_block5_e₂]; simp
  · exact hperp
  · exact block5_span
  · rw [Ne, block5_b_eq, symM_block5_z₀]
    simp
  · refine hout _ fun c hc => ?_
    rw [symM_block5_τ_z₁, symM_block5_τ_e₁] at hc
    have h1 := congrFun (congrFun hc 0) 0
    have h2 := congrFun (congrFun hc 0) 1
    simp at h1 h2
    linarith
  · refine hout _ fun c hc => ?_
    rw [block5.τ_z₂, symM_sub, symM_block5_b_z₀, symM_block5_v, symM_block5_τ_e₁] at hc
    have h1 := congrFun (congrFun hc 0) 2
    simp at h1
  · refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [n0, n1, nv]
    norm_num
  · refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [n1, n2, nv]
    norm_num
  · intro k
    exact (isSquare_psiU (fun k => cond k 2 1) k).map conj5Hom

end Paper4
