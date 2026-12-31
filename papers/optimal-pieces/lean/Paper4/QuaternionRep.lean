import Paper4.Quaternions
import Paper4.RotationSystem
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.NumberTheory.Real.Irrational

/-!
# Paper 4: rotations from quaternions, and blocks of dimension three (Lemma 6)

A unit quaternion `q` acts on the purely imaginary quaternions by `x ↦ q x q⁻¹`. This gives rotations of the
three-dimensional space. The quaternions `u ^ N` and `s` give the first example of the rotations in Lemma 6.
-/

namespace Paper4

open Quaternion FreeGroup
open scoped RealInnerProductSpace

section Centralizer

/-- Two quaternions that commute with a quaternion outside of the real numbers commute with each other. -/
theorem comm_of_comm {q y p : ℍ[ℝ]} (hq : ∀ r : ℝ, q ≠ r) (h1 : q * y = y * q) (h2 : q * p = p * q) : y * p = p * y := by
  have a1 := congrArg QuaternionAlgebra.imI h1
  have a2 := congrArg QuaternionAlgebra.imJ h1
  have a3 := congrArg QuaternionAlgebra.imK h1
  have b1 := congrArg QuaternionAlgebra.imI h2
  have b2 := congrArg QuaternionAlgebra.imJ h2
  have b3 := congrArg QuaternionAlgebra.imK h2
  simp only [imI_mul, imJ_mul, imK_mul] at a1 a2 a3 b1 b2 b3
  have A1 : q.imJ * y.imK = q.imK * y.imJ := by linear_combination a1 / 2
  have A2 : q.imK * y.imI = q.imI * y.imK := by linear_combination a2 / 2
  have A3 : q.imI * y.imJ = q.imJ * y.imI := by linear_combination a3 / 2
  have B1 : q.imJ * p.imK = q.imK * p.imJ := by linear_combination b1 / 2
  have B2 : q.imK * p.imI = q.imI * p.imK := by linear_combination b2 / 2
  have B3 : q.imI * p.imJ = q.imJ * p.imI := by linear_combination b3 / 2
  have hne : q.imI ≠ 0 ∨ q.imJ ≠ 0 ∨ q.imK ≠ 0 := by
    by_contra h
    push Not at h
    refine hq q.re ?_
    ext <;> simp [h.1, h.2.1, h.2.2]
  have key : y.imJ * p.imK = y.imK * p.imJ ∧ y.imK * p.imI = y.imI * p.imK ∧ y.imI * p.imJ = y.imJ * p.imI := by
    rcases hne with h | h | h
    · refine ⟨mul_left_cancel₀ h ?_, mul_left_cancel₀ h ?_, mul_left_cancel₀ h ?_⟩
      · linear_combination p.imK * A3 + p.imJ * A2 + y.imI * B1
      · linear_combination -p.imI * A2 + y.imI * B2
      · linear_combination y.imI * B3 - p.imI * A3
    · refine ⟨mul_left_cancel₀ h ?_, mul_left_cancel₀ h ?_, mul_left_cancel₀ h ?_⟩
      · linear_combination y.imJ * B1 - p.imJ * A1
      · linear_combination p.imI * A1 + y.imJ * B2 + p.imK * A3
      · linear_combination -p.imJ * A3 + y.imJ * B3
    · refine ⟨mul_left_cancel₀ h ?_, mul_left_cancel₀ h ?_, mul_left_cancel₀ h ?_⟩
      · linear_combination -p.imK * A1 + y.imK * B1
      · linear_combination y.imK * B2 - p.imK * A2
      · linear_combination p.imJ * A2 + y.imK * B3 + p.imI * A1
  ext
  · simp only [re_mul]; ring
  · simp only [imI_mul]; linear_combination 2 * key.1
  · simp only [imJ_mul]; linear_combination 2 * key.2.1
  · simp only [imK_mul]; linear_combination 2 * key.2.2

end Centralizer

section Units

/-- The group of unit quaternions. -/
def unitQ : Subgroup ℍ[ℝ]ˣ where
  carrier := {q | normSq (q : ℍ[ℝ]) = 1}
  one_mem' := by
    change normSq ((1 : ℍ[ℝ]ˣ) : ℍ[ℝ]) = 1
    rw [Units.val_one, _root_.map_one]
  mul_mem' := fun {p q} hp hq => by
    change normSq ((p * q : ℍ[ℝ]ˣ) : ℍ[ℝ]) = 1
    rw [Units.val_mul, _root_.map_mul, show normSq (p : ℍ[ℝ]) = 1 from hp, show normSq (q : ℍ[ℝ]) = 1 from hq, one_mul]
  inv_mem' := fun {q} hq => by
    change normSq ((q⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) = 1
    have h1 : normSq ((q⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) * normSq (q : ℍ[ℝ]) = 1 := by
      rw [← _root_.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, _root_.map_one]
    rwa [show normSq (q : ℍ[ℝ]) = 1 from hq, mul_one] at h1

/-- The value of a unit quaternion. -/
def qval (q : unitQ) : ℍ[ℝ] := ((q : ℍ[ℝ]ˣ) : ℍ[ℝ])

theorem normSq_qval (q : unitQ) : normSq (qval q) = 1 := q.2

theorem qval_mul (p q : unitQ) : qval (p * q) = qval p * qval q := rfl

theorem qval_one : qval 1 = 1 := rfl

theorem qval_injective : Function.Injective qval := fun _ _ h => Subtype.ext (Units.ext h)

theorem star_qval_mul (q : unitQ) : star (qval q) * qval q = 1 := by
  rw [star_mul_self, normSq_qval, coe_one]

theorem qval_mul_star (q : unitQ) : qval q * star (qval q) = 1 := by
  rw [self_mul_star, normSq_qval, coe_one]

theorem qval_inv (q : unitQ) : qval q⁻¹ = star (qval q) := by
  have h1 : qval q⁻¹ * qval q = 1 := by rw [← qval_mul, inv_mul_cancel, qval_one]
  calc qval q⁻¹ = qval q⁻¹ * (qval q * star (qval q)) := by rw [qval_mul_star, mul_one]
    _ = star (qval q) := by rw [← mul_assoc, h1, one_mul]

/-- The generators as unit quaternions. -/
noncomputable def genU (b : Bool) : unitQ := ⟨gen b, normSq_gen b⟩

/-- The homomorphism `ψ` with values in the unit quaternions. -/
noncomputable def psiU (e : Bool → ℕ) : FreeGroup Bool →* unitQ := FreeGroup.lift fun b => genU b ^ e b

theorem psiU_of (e : Bool → ℕ) (b : Bool) : psiU e (of b) = genU b ^ e b := by rw [psiU, FreeGroup.lift_apply_of]

theorem coe_psiU (e : Bool → ℕ) (g : FreeGroup Bool) : ((psiU e g : unitQ) : ℍ[ℝ]ˣ) = psi e g := by
  have h : unitQ.subtype.comp (psiU e) = psi e := by
    refine FreeGroup.ext_hom _ _ fun b => ?_
    rw [MonoidHom.comp_apply, psiU_of, psi, FreeGroup.lift_apply_of]
    rfl
  exact DFunLike.congr_fun h g

theorem psiU_not_real {e : Bool → ℕ} (he : ∀ b, 1 ≤ e b) {g : FreeGroup Bool} (hg : g ≠ 1) (r : ℝ) :
    qval (psiU e g) ≠ r := by
  rw [qval, coe_psiU]
  exact psi_not_real he hg r

theorem psiU_injective {e : Bool → ℕ} (he : ∀ b, 1 ≤ e b) : Function.Injective (psiU e) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  by_contra h
  refine psiU_not_real he h 1 ?_
  rw [hg, qval_one, coe_one]

/-- The number `1 / √5`. -/
noncomputable def r5 : ℝ := (Real.sqrt 5)⁻¹

theorem r5_mul_self : r5 * r5 = 1 / 5 := by
  rw [r5, ← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]

/-- Square roots of the generators. -/
noncomputable def rootU (b : Bool) : unitQ :=
  let v : ℍ[ℝ] := cond b ⟨r5, 2 * r5, 0, 0⟩ ⟨r5, 0, 0, 2 * r5⟩
  have hv : normSq v = 1 := by
    have h5 := r5_mul_self
    rw [normSq_def']
    cases b <;> simp only [v, cond_true, cond_false] <;> linarith
  ⟨⟨v, star v, by rw [self_mul_star, hv, coe_one], by rw [star_mul_self, hv, coe_one]⟩, hv⟩

theorem rootU_mul_self (b : Bool) : rootU b * rootU b = genU b := by
  refine qval_injective ?_
  have h5 := r5_mul_self
  rw [qval_mul]
  cases b
  · change (⟨r5, 0, 0, 2 * r5⟩ : ℍ[ℝ]) * ⟨r5, 0, 0, 2 * r5⟩ = (5 : ℝ)⁻¹ • castH ℝ (letterZ (false, true))
    ext <;> simp [castH, letterZ] <;> linarith
  · change (⟨r5, 2 * r5, 0, 0⟩ : ℍ[ℝ]) * ⟨r5, 2 * r5, 0, 0⟩ = (5 : ℝ)⁻¹ • castH ℝ (letterZ (true, true))
    ext <;> simp [castH, letterZ] <;> linarith

theorem isSquare_psiU (e : Bool → ℕ) (b : Bool) : IsSquare (psiU e (of b)) := by
  refine ⟨rootU b ^ e b, ?_⟩
  rw [psiU_of, ← rootU_mul_self, (Commute.refl _).mul_pow]

theorem qval_genU_true : qval (genU true) = ⟨-3 / 5, 4 / 5, 0, 0⟩ := by
  change (5 : ℝ)⁻¹ • castH ℝ (letterZ (true, true)) = _
  ext <;> simp [castH, letterZ] <;> norm_num

theorem qval_genU_false : qval (genU false) = ⟨-3 / 5, 0, 0, 4 / 5⟩ := by
  change (5 : ℝ)⁻¹ • castH ℝ (letterZ (false, true)) = _
  ext <;> simp [castH, letterZ] <;> norm_num

end Units

section Angle

/-- The angle `θ` with `cos θ = -3 / 5` and `sin θ = 4 / 5`. -/
noncomputable def theta : ℝ := Real.arccos (-3 / 5)

theorem cos_theta : Real.cos theta = -3 / 5 := Real.cos_arccos (by norm_num) (by norm_num)

theorem sin_theta : Real.sin theta = 4 / 5 := by
  rw [theta, Real.sin_arccos, show (1 : ℝ) - (-3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The powers of `u` lie in the complex plane spanned by `1` and `i`, and `u ^ N` has the angle `N θ`. -/
theorem genU_true_pow (N : ℕ) : qval (genU true ^ N) = ⟨Real.cos (N * theta), Real.sin (N * theta), 0, 0⟩ := by
  induction N with
  | zero => rw [pow_zero, qval_one]; ext <;> simp
  | succ N ih =>
    rw [pow_succ, qval_mul, ih, qval_genU_true, Nat.cast_succ, add_mul, one_mul, Real.cos_add, Real.sin_add, cos_theta, sin_theta]
    ext
    · simp only [re_mul]; ring
    · simp only [imI_mul]; ring
    · simp only [imJ_mul]; ring
    · simp only [imK_mul]; ring

/-- **The number `θ / π` is irrational**, because `u ^ l` is not real for `l ≠ 0`. -/
theorem irrational_theta : Irrational (theta / Real.pi) := by
  rintro ⟨q, hq⟩
  -- if `θ / π` is `a / l`, then the quaternion `u ^ l` is real
  have h1 : (q.den : ℝ) * theta = q.num * Real.pi := by
    have h2 : (q : ℝ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
    have h3 := Real.pi_ne_zero
    rw [← h2, hq]
    field_simp
  refine psiU_not_real (e := fun _ => 1) (fun _ => le_rfl) (g := of true ^ q.den) (fun h2 => ?_) (Real.cos (q.den * theta)) ?_
  · have h3 := congrArg (expSum true) h2
    rw [← zpow_natCast, expSum_zpow, _root_.map_one] at h3
    exact q.den_ne_zero (by exact_mod_cast Multiplicative.ofAdd.injective h3)
  · rw [_root_.map_pow, psiU_of, pow_one, genU_true_pow, h1, Real.sin_int_mul_pi]
    ext <;> simp

/-- A multiple of `θ` with a nonzero integral factor is not a multiple of `π`. -/
theorem int_mul_theta_ne {l : ℤ} (hl : l ≠ 0) (a : ℤ) : (l : ℝ) * theta ≠ a * Real.pi := by
  intro h
  refine (irrational_iff_ne_rational _).1 irrational_theta a l hl ?_
  have h2 : (l : ℝ) ≠ 0 := by exact_mod_cast hl
  have h3 := Real.pi_ne_zero
  field_simp
  linarith

/-- **A rotation of the plane through a nonzero multiple of `θ`** moves every point except for the origin. -/
theorem plane_fixed {l : ℤ} (hl : l ≠ 0) {x y : ℝ} (h1 : Real.cos (l * theta) * x - Real.sin (l * theta) * y = x)
    (h2 : Real.sin (l * theta) * x + Real.cos (l * theta) * y = y) : x = 0 ∧ y = 0 := by
  have h3 : Real.cos (l * theta) ≠ 1 := fun h => by
    obtain ⟨a, ha⟩ := (Real.cos_eq_one_iff _).1 h
    exact int_mul_theta_ne hl (2 * a) (by push_cast; linarith)
  have h4 := Real.sin_sq_add_cos_sq (l * theta)
  generalize Real.cos (l * theta) = c at *
  generalize Real.sin (l * theta) = d at *
  have h5 : 2 * (1 - c) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.2 (Ne.symm h3))
  constructor
  · refine (mul_eq_zero.1 (show 2 * (1 - c) * x = 0 from ?_)).resolve_left h5
    linear_combination (c - 1) * h1 + d * h2 - x * h4
  · refine (mul_eq_zero.1 (show 2 * (1 - c) * y = 0 from ?_)).resolve_left h5
    linear_combination -d * h1 + (c - 1) * h2 - y * h4

/-- The numbers `cos (2 N θ)`, `N ≥ 1`, are different from each other. -/
theorem cos_theta_injective : Function.Injective fun N : ℕ => Real.cos (2 * (N + 1 : ℕ) * theta) := by
  intro N M h
  obtain ⟨a, h1 | h1⟩ := Real.cos_eq_cos_iff.1 h
  · by_contra hne
    refine int_mul_theta_ne (l := 2 * ((M + 1 : ℕ) - (N + 1 : ℕ) : ℤ)) (by omega) (2 * a) ?_
    push_cast at h1 ⊢
    linarith
  · exfalso
    refine int_mul_theta_ne (l := 2 * ((M + 1 : ℕ) + (N + 1 : ℕ) : ℤ)) (by omega) (2 * a) ?_
    push_cast at h1 ⊢
    linarith

end Angle

end Paper4
