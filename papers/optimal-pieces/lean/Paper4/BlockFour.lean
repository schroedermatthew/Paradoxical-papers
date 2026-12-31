import Paper4.Blocks

/-!
# Paper 4: a block of dimension four (Lemma 6)
-/

namespace Paper4

open Quaternion FreeGroup
open scoped RealInnerProductSpace

/-- The four-dimensional space as the space of all quaternions. -/
def emb4 (x : EuclideanSpace ℝ (Fin 4)) : ℍ[ℝ] := ⟨x 0, x 1, x 2, x 3⟩

/-- The coordinates of a quaternion. -/
def co4 (q : ℍ[ℝ]) : EuclideanSpace ℝ (Fin 4) := !₂[q.re, q.imI, q.imJ, q.imK]

theorem emb4_co4 (q : ℍ[ℝ]) : emb4 (co4 q) = q := rfl

theorem emb4_injective : Function.Injective emb4 := by
  intro x y h
  ext i
  fin_cases i
  · exact congrArg QuaternionAlgebra.re h
  · exact congrArg QuaternionAlgebra.imI h
  · exact congrArg QuaternionAlgebra.imJ h
  · exact congrArg QuaternionAlgebra.imK h

theorem emb4_add (x y : EuclideanSpace ℝ (Fin 4)) : emb4 (x + y) = emb4 x + emb4 y := by ext <;> simp [emb4]

theorem emb4_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : emb4 (c • x) = c • emb4 x := by ext <;> simp [emb4]

theorem norm_emb4 (x : EuclideanSpace ℝ (Fin 4)) : ‖emb4 x‖ = ‖x‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [sq, ← normSq_eq_norm_mul_self, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, normSq_def']
  simp [emb4]

theorem norm_qval (q : unitQ) : ‖qval q‖ = 1 := by
  have h2 := normSq_eq_norm_mul_self (qval q)
  rw [normSq_qval] at h2
  nlinarith [norm_nonneg (qval q)]

/-- The map `x ↦ p x q⁻¹`. -/
def two4 (p : unitQ × unitQ) : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun x := co4 (qval p.1 * emb4 x * star (qval p.2))
  invFun x := co4 (star (qval p.1) * emb4 x * qval p.2)
  map_add' x y := emb4_injective (by
    rw [emb4_add, emb4_add, emb4_co4, emb4_co4, emb4_co4, mul_add, add_mul])
  map_smul' c x := emb4_injective (by
    rw [RingHom.id_apply, emb4_smul, emb4_smul, emb4_co4, emb4_co4, mul_smul_comm, smul_mul_assoc])
  left_inv x := emb4_injective (by
    calc star (qval p.1) * (qval p.1 * emb4 x * star (qval p.2)) * qval p.2 =
        (star (qval p.1) * qval p.1) * emb4 x * (star (qval p.2) * qval p.2) := by simp only [mul_assoc]
      _ = emb4 x := by rw [star_qval_mul, star_qval_mul, one_mul, mul_one])
  right_inv x := emb4_injective (by
    calc qval p.1 * (star (qval p.1) * emb4 x * qval p.2) * star (qval p.2) =
        (qval p.1 * star (qval p.1)) * emb4 x * (qval p.2 * star (qval p.2)) := by simp only [mul_assoc]
      _ = emb4 x := by rw [qval_mul_star, qval_mul_star, one_mul, mul_one])
  norm_map' x := by
    change ‖co4 (qval p.1 * emb4 x * star (qval p.2))‖ = ‖x‖
    rw [← norm_emb4, emb4_co4, norm_mul, norm_mul, _root_.norm_star, norm_qval, norm_qval, one_mul, mul_one, norm_emb4]

theorem emb4_two4 (p : unitQ × unitQ) (x : EuclideanSpace ℝ (Fin 4)) :
    emb4 (two4 p x) = qval p.1 * emb4 x * star (qval p.2) := rfl

/-- The homomorphism to the rotations of the four-dimensional space. -/
def two4Hom : unitQ × unitQ →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) where
  toFun := two4
  map_one' := LinearIsometryEquiv.ext fun x => emb4_injective (by
    rw [emb4_two4]
    change qval 1 * emb4 x * star (qval 1) = emb4 x
    rw [qval_one, star_one, one_mul, mul_one])
  map_mul' p q := LinearIsometryEquiv.ext fun x => emb4_injective (by
    change qval (p.1 * q.1) * emb4 x * star (qval (p.2 * q.2)) =
      qval p.1 * (qval q.1 * emb4 x * star (qval q.2)) * star (qval p.2)
    rw [qval_mul, qval_mul, star_mul]
    simp only [mul_assoc])

theorem two4Hom_eq_self {p : unitQ × unitQ} {x : EuclideanSpace ℝ (Fin 4)} :
    two4Hom p x = x ↔ qval p.1 * emb4 x = emb4 x * qval p.2 := by
  rw [← emb4_injective.eq_iff]
  change qval p.1 * emb4 x * star (qval p.2) = emb4 x ↔ _
  constructor
  · intro h
    calc qval p.1 * emb4 x = qval p.1 * emb4 x * star (qval p.2) * qval p.2 := by
          rw [mul_assoc, star_qval_mul, mul_one]
      _ = _ := by rw [h]
  · intro h
    rw [h, mul_assoc, qval_mul_star, mul_one]

/-- The map `x ↦ u ^ N x u ^ (-N)` fixes the plane of `1` and `i`, and it turns the plane of `j` and `k` through the angle `2 N θ`. -/
theorem two4Hom_genU_pow (N : ℕ) (x : EuclideanSpace ℝ (Fin 4)) : two4Hom (genU true ^ N, genU true ^ N) x =
    !₂[x 0, x 1, Real.cos (2 * N * theta) * x 2 - Real.sin (2 * N * theta) * x 3,
      Real.sin (2 * N * theta) * x 2 + Real.cos (2 * N * theta) * x 3] := by
  refine emb4_injective ?_
  have h1 := Real.sin_sq_add_cos_sq (N * theta)
  change qval (genU true ^ N) * emb4 x * star (qval (genU true ^ N)) = _
  rw [genU_true_pow, mul_assoc (2 : ℝ) N theta, Real.cos_two_mul', Real.sin_two_mul]
  ext
  · simp [emb4]; linear_combination x 0 * h1
  · simp [emb4]; linear_combination x 1 * h1
  · simp [emb4]; ring
  · simp [emb4]; ring

/-- **Powers of `u` fix only the plane of `1` and `i`.** They turn the plane of `j` and `k` through a nonzero multiple of `θ`. -/
theorem two4Hom_pow_eq_self {N : ℕ} (hN : 1 ≤ N) {x : EuclideanSpace ℝ (Fin 4)} :
    two4Hom (genU true ^ N, genU true ^ N) x = x ↔ x 2 = 0 ∧ x 3 = 0 := by
  rw [two4Hom_genU_pow]
  constructor
  · intro h
    have h1 := congrFun (congrArg WithLp.ofLp h) 2
    have h2 := congrFun (congrArg WithLp.ofLp h) 3
    simp only [Matrix.cons_val] at h1 h2
    exact plane_fixed (l := 2 * N) (by omega) (by push_cast; exact h1) (by push_cast; exact h2)
  · rintro ⟨h1, h2⟩
    ext i
    fin_cases i <;> simp [h1, h2]

/-- The first homomorphism, `b ↦ u` and `τ ↦ s²`. -/
noncomputable def left4 : FreeGroup Bool →* unitQ := psiU fun k => cond k 1 2

/-- The second homomorphism, `b ↦ u` and `τ ↦ 1`. -/
noncomputable def right4 : FreeGroup Bool →* unitQ := psiU fun k => cond k 1 0

theorem left4_injective : Function.Injective left4 := by
  refine psiU_injective fun k => ?_
  cases k
  · exact one_le_two
  · exact le_rfl

/-- The second homomorphism has commuting values. -/
theorem right4_comm (g h : FreeGroup Bool) : right4 g * right4 h = right4 h * right4 g := by
  have h1 : ∀ g, right4 g ∈ Subgroup.zpowers (genU true) := by
    have h2 : right4.range ≤ Subgroup.zpowers (genU true) := by
      rw [right4, psiU, FreeGroup.range_lift_eq_closure, Subgroup.closure_le]
      rintro _ ⟨b, rfl⟩
      cases b
      · exact Subgroup.one_mem _
      · exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
    exact fun g => h2 ⟨g, rfl⟩
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (h1 g)
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (h1 h)
  rw [← hi, ← hj, zpow_mul_comm]

/-- **A block of dimension four.** -/
noncomputable def block4 : RotationData (EuclideanSpace ℝ (Fin 4)) where
  rot := two4Hom.comp (left4.prod right4)
  e₁ := !₂[1, 0, 0, 0]
  e₂ := !₂[-7 / 25, 0, 0, 0]

/-- The rotation `b` turns the plane of `j` and `k` through the angle `2 θ`. -/
theorem block4_b (x : EuclideanSpace ℝ (Fin 4)) : block4.b x =
    !₂[x 0, x 1, Real.cos (2 * theta) * x 2 - Real.sin (2 * theta) * x 3,
      Real.sin (2 * theta) * x 2 + Real.cos (2 * theta) * x 3] := by
  have h1 : block4.b x = two4Hom (genU true ^ 1, genU true ^ 1) x := by
    change two4Hom (left4 (of true), right4 (of true)) x = _
    rw [left4, right4, psiU_of, psiU_of]
    rfl
  rw [h1, two4Hom_genU_pow, Nat.cast_one, mul_one]

theorem block4_τ (x : EuclideanSpace ℝ (Fin 4)) : block4.τ x =
    !₂[-7 / 25 * x 0 + 24 / 25 * x 3, -7 / 25 * x 1 + 24 / 25 * x 2, -24 / 25 * x 1 - 7 / 25 * x 2,
      -24 / 25 * x 0 - 7 / 25 * x 3] := by
  refine emb4_injective ?_
  change qval (left4 (of false)) * emb4 x * star (qval (right4 (of false))) = _
  rw [left4, right4, psiU_of, psiU_of, cond_false, cond_false, pow_zero, qval_one, star_one, mul_one, sq, qval_mul,
    qval_genU_false]
  ext
  · simp [emb4]; ring
  · simp [emb4]; ring
  · simp [emb4]; ring
  · simp [emb4]; ring

/-- The vectors `e = 1` and `f = k`. -/
theorem block4_frame : block4.Frame !₂[0, 0, 0, 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ‖(!₂[1, 0, 0, 0] : EuclideanSpace ℝ (Fin 4))‖ = 1
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
    simp
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
    simp
  · change ⟪(!₂[1, 0, 0, 0] : EuclideanSpace ℝ (Fin 4)), !₂[0, 0, 0, 1]⟫ = 0
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    simp
  · rw [block4_b]
    ext i
    fin_cases i <;> simp [block4]
  · rw [block4_τ]
    ext i
    fin_cases i <;> simp [block4] <;> norm_num
  · rw [block4_τ]
    ext i
    fin_cases i <;> simp [block4] <;> norm_num
  · ext i
    fin_cases i <;> simp [block4]

/-- The points orthogonal to the axis. -/
theorem block4_plane {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ (axisOf block4.b)ᗮ) : x 0 = 0 ∧ x 1 = 0 := by
  have h1 := mem_axisOf_orthogonal.1 hx !₂[1, 0, 0, 0] (by rw [block4_b]; ext i; fin_cases i <;> simp)
  have h2 := mem_axisOf_orthogonal.1 hx !₂[0, 1, 0, 0] (by rw [block4_b]; ext i; fin_cases i <;> simp)
  rw [PiLp.inner_apply, Fin.sum_univ_four] at h1 h2
  exact ⟨by simpa using h1, by simpa using h2⟩

/-- **Lemma 6 for the block of dimension four.** -/
theorem block4_strong : block4.Strong := by
  have hD : Real.sin (2 * theta) ≠ 0 := fun h => by
    obtain ⟨a, ha⟩ := Real.sin_eq_zero_iff.1 h
    exact int_mul_theta_ne (l := 2) (by norm_num) a (by push_cast; linarith)
  have hC : Real.cos (2 * theta) < 1 := by
    have h1 := Real.sin_sq_add_cos_sq (2 * theta)
    have h2 : 0 < Real.sin (2 * theta) ^ 2 := by positivity
    nlinarith
  have hrot : ∀ g x, block4.rot g x = x ↔ qval (left4 g) * emb4 x = emb4 x * qval (right4 g) := fun g x =>
    two4Hom_eq_self
  have hpow : ∀ n : ℕ, block4.rot (of true ^ n) = two4Hom (genU true ^ n, genU true ^ n) := fun n => by
    change two4Hom (left4 (of true ^ n), right4 (of true ^ n)) = _
    rw [_root_.map_pow, _root_.map_pow, left4, right4, psiU_of, psiU_of, cond_true, cond_true, pow_one]
  have hfix : ∀ x, block4.b x = x ↔ x 2 = 0 ∧ x 3 = 0 := by
    intro x
    have h2 := two4Hom_pow_eq_self le_rfl (x := x)
    rwa [← hpow, pow_one] at h2
  have hv : block4.v = !₂[0, 0, 0, 24 / 25] := by
    rw [block4_frame.v_eq]
    ext i
    fin_cases i <;> simp
  have hperp : ∀ y, block4.b y = y → ⟪block4.v, y⟫ = 0 := by
    intro y hy
    obtain ⟨h2, h3⟩ := (hfix y).1 hy
    rw [hv, PiLp.inner_apply, Fin.sum_univ_four]
    simp [h3]
  obtain ⟨o0, o1, o2, l1, l2⟩ := block4_frame.outside hperp (by
    rw [block4_b, PiLp.inner_apply, Fin.sum_univ_four]
    simpa using hC)
  constructor
  · -- cyclic stabilizers
    intro x hx g h hg hh
    have hx' : emb4 x ≠ 0 := by
      intro h1
      refine hx (emb4_injective ?_)
      rw [h1]
      ext <;> simp [emb4]
    have h1 := (hrot g x).1 hg
    have h2 := (hrot h x).1 hh
    refine left4_injective (qval_injective ?_)
    rw [_root_.map_mul, _root_.map_mul, qval_mul, qval_mul]
    refine mul_right_cancel₀ hx' ?_
    calc qval (left4 g) * qval (left4 h) * emb4 x = emb4 x * (qval (right4 g) * qval (right4 h)) := by
          rw [mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
      _ = emb4 x * (qval (right4 h) * qval (right4 g)) := by rw [← qval_mul, ← qval_mul, right4_comm]
      _ = qval (left4 h) * qval (left4 g) * emb4 x := by
          rw [mul_assoc _ _ (emb4 x), h1, ← mul_assoc (qval (left4 h)), h2, mul_assoc]
  · -- powers of `b`
    intro x j hj hx
    have h2 := RotationData.fix_natAbs hx
    rw [hpow] at h2
    exact (hfix x).2 ((two4Hom_pow_eq_self (Int.natAbs_pos.2 hj)).1 h2)
  · intro h
    have h1 := block4_frame.norm_e
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  · exact block4_frame.b_e
  · rw [hfix]; simp [block4]
  · exact hperp
  · -- the vectors `v` and `b v` are independent in the plane orthogonal to the axis
    intro x hx
    obtain ⟨h0, h1⟩ := block4_plane hx
    refine RotationData.mem_shifts_of_eq ((x 3 + Real.cos (2 * theta) * (x 2 / Real.sin (2 * theta))) * (25 / 24))
      (-(x 2 / Real.sin (2 * theta)) * (25 / 24)) ?_
    rw [block4_b, hv]
    ext i
    fin_cases i
    · simp [h0]
    · simp [h1]
    · simp; field_simp
    · simp; ring
  · exact o0
  · exact o1
  · exact o2
  · exact l1
  · exact l2
  · intro k
    obtain ⟨p, hp⟩ := isSquare_psiU (fun k => cond k 1 2) k
    obtain ⟨q, hq⟩ := isSquare_psiU (fun k => cond k 1 0) k
    refine ⟨two4Hom (p, q), ?_⟩
    rw [← _root_.map_mul]
    change two4Hom (left4 (of k), right4 (of k)) = _
    rw [left4, right4, hp, hq]
    rfl

/-- The block of dimension four is rational. -/
theorem block4_ratPart : block4.RatPart := by
  refine ⟨fun g x hx => ?_, fun i => ?_, fun i => ?_⟩
  · obtain ⟨p, hp⟩ := psiU_mem_ratQ (fun k => cond k 1 2) g
    obtain ⟨q, hq⟩ := psiU_mem_ratQ (fun k => cond k 1 0) g
    choose y hy using hx
    let y' : ℍ[ℚ] := ⟨y 0, y 1, y 2, y 3⟩
    have h1 : emb4 (block4.rot g x) =
        ⟨(p * y' * star q).re, (p * y' * star q).imI, (p * y' * star q).imJ, (p * y' * star q).imK⟩ := by
      change qval (left4 g) * emb4 x * star (qval (right4 g)) = _
      rw [left4, right4, hp, hq]
      ext
      · simp [emb4, y', hy]; ring
      · simp [emb4, y', hy]; ring
      · simp [emb4, y', hy]; ring
      · simp [emb4, y', hy]; ring
    intro i
    fin_cases i
    · exact ⟨_, congrArg QuaternionAlgebra.re h1⟩
    · exact ⟨_, congrArg QuaternionAlgebra.imI h1⟩
    · exact ⟨_, congrArg QuaternionAlgebra.imJ h1⟩
    · exact ⟨_, congrArg QuaternionAlgebra.imK h1⟩
  · fin_cases i
    · exact ⟨1, by simp [block4]⟩
    · exact ⟨0, by simp [block4]⟩
    · exact ⟨0, by simp [block4]⟩
    · exact ⟨0, by simp [block4]⟩
  · fin_cases i
    · exact ⟨-7 / 25, by simp [block4]⟩
    · exact ⟨0, by simp [block4]⟩
    · exact ⟨0, by simp [block4]⟩
    · exact ⟨0, by simp [block4]⟩

end Paper4
