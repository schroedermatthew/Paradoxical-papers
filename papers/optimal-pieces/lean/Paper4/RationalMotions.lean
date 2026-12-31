import Paper4.LowerBounds
import Mathlib.NumberTheory.Real.Irrational

/-!
# Paper 4: rational points and rational motions (Section 1.2)

`G_n` is the group of the motions `x ↦ R x + v` with a rational rotation matrix `R` of determinant one and a rational vector
`v`. We describe it as the group of all isometries that preserve the orientation and the set of rational points.
-/

namespace Paper4

open Set Topology
open scoped RealInnerProductSpace

section Direct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem orthogonalPart_eq {s : E ≃ᵢ E} {ρ : E ≃ₗᵢ[ℝ] E} {v : E} (h : ∀ x, s x = ρ x + v) : orthogonalPart s = ρ := by
  have h0 : s 0 = v := by rw [h, map_zero, zero_add]
  ext x
  have h1 := apply_eq s x
  rw [h, h0] at h1
  exact (add_right_cancel h1).symm

theorem orthogonalPart_mul (s t : E ≃ᵢ E) : orthogonalPart (s * t) = orthogonalPart s * orthogonalPart t := by
  refine orthogonalPart_eq (v := orthogonalPart s (t 0) + s 0) fun x => ?_
  change s (t x) = orthogonalPart s (orthogonalPart t x) + _
  rw [apply_eq s, apply_eq t x, map_add]
  abel

theorem orthogonalPart_one : orthogonalPart (1 : E ≃ᵢ E) = 1 :=
  orthogonalPart_eq (v := 0) fun x => by rw [add_zero]; rfl

/-- The determinant of a linear isometry. -/
noncomputable def detOf (ρ : E ≃ₗᵢ[ℝ] E) : ℝ := LinearMap.det (ρ.toLinearEquiv : E →ₗ[ℝ] E)

theorem detOf_mul (ρ σ : E ≃ₗᵢ[ℝ] E) : detOf (ρ * σ) = detOf ρ * detOf σ := by
  rw [detOf, detOf, detOf, ← LinearMap.det_comp]
  rfl

theorem detOf_one : detOf (1 : E ≃ₗᵢ[ℝ] E) = 1 := by
  rw [detOf]
  exact LinearMap.det_id

theorem detOf_inv (ρ : E ≃ₗᵢ[ℝ] E) : detOf ρ⁻¹ * detOf ρ = 1 := by
  rw [← detOf_mul, inv_mul_cancel, detOf_one]

/-- The motions that preserve the orientation. -/
def directMotions (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Subgroup (E ≃ᵢ E) where
  carrier := {s | detOf (orthogonalPart s) = 1}
  one_mem' := by
    rw [mem_setOf_eq, orthogonalPart_one, detOf_one]
  mul_mem' := fun {s t} hs ht => by
    rw [mem_setOf_eq] at *
    rw [orthogonalPart_mul, detOf_mul, hs, ht, one_mul]
  inv_mem' := fun {s} hs => by
    rw [mem_setOf_eq] at *
    have h1 : detOf (orthogonalPart (s⁻¹ * s)) = 1 := by rw [inv_mul_cancel, orthogonalPart_one, detOf_one]
    rw [orthogonalPart_mul, detOf_mul, hs, mul_one] at h1
    exact h1

theorem mem_directMotions {s : E ≃ᵢ E} : s ∈ directMotions E ↔ detOf (orthogonalPart s) = 1 := Iff.rfl

theorem mem_directMotions_of_eq {s : E ≃ᵢ E} {ρ : E ≃ₗᵢ[ℝ] E} {v : E} (h : ∀ x, s x = ρ x + v) (hρ : detOf ρ = 1) :
    s ∈ directMotions E := by rw [mem_directMotions, orthogonalPart_eq h, hρ]

end Direct

section Points

variable {ι : Type*} [Fintype ι]

/-- The rational points of `ℝ^ι`. -/
def ratPoints (ι : Type*) [Fintype ι] : Set (EuclideanSpace ℝ ι) := {x | ∀ i, ∃ q : ℚ, x i = q}

theorem ratPoints_zero : (0 : EuclideanSpace ℝ ι) ∈ ratPoints ι := fun _ => ⟨0, by simp⟩

theorem ratPoints_add {x y : EuclideanSpace ℝ ι} (hx : x ∈ ratPoints ι) (hy : y ∈ ratPoints ι) : x + y ∈ ratPoints ι :=
  fun i => by
    obtain ⟨p, hp⟩ := hx i
    obtain ⟨q, hq⟩ := hy i
    exact ⟨p + q, by simp [hp, hq]⟩

theorem ratPoints_neg {x : EuclideanSpace ℝ ι} (hx : x ∈ ratPoints ι) : -x ∈ ratPoints ι := fun i => by
  obtain ⟨p, hp⟩ := hx i
  exact ⟨-p, by simp [hp]⟩

theorem ratPoints_sub {x y : EuclideanSpace ℝ ι} (hx : x ∈ ratPoints ι) (hy : y ∈ ratPoints ι) : x - y ∈ ratPoints ι := by
  rw [sub_eq_add_neg]
  exact ratPoints_add hx (ratPoints_neg hy)

theorem ratPoints_smul {x : EuclideanSpace ℝ ι} (q : ℚ) (hx : x ∈ ratPoints ι) : (q : ℝ) • x ∈ ratPoints ι := fun i => by
  obtain ⟨p, hp⟩ := hx i
  exact ⟨q * p, by simp [hp]⟩

theorem ratPoints_inner {x y : EuclideanSpace ℝ ι} (hx : x ∈ ratPoints ι) (hy : y ∈ ratPoints ι) :
    ∃ q : ℚ, ⟪x, y⟫ = q := by
  choose p hp using hx
  choose q hq using hy
  refine ⟨∑ i, q i * p i, ?_⟩
  rw [PiLp.inner_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hp, hq]
  simp

theorem ratPoints_norm_sq {x : EuclideanSpace ℝ ι} (hx : x ∈ ratPoints ι) : ∃ q : ℚ, ‖x‖ ^ 2 = q := by
  rw [← real_inner_self_eq_norm_sq]
  exact ratPoints_inner hx hx

theorem ratBall_eq (n : ℕ) (r : ℝ) : ratBall n r = {x | x ∈ ratPoints (Fin n) ∧ ‖x‖ < r} := rfl

instance countable_ratPoints : Countable (ratPoints ι) := by
  have h : Function.Injective fun (x : ratPoints ι) (i : ι) => (x.2 i).choose := by
    intro x y e
    refine Subtype.ext ?_
    ext i
    rw [(x.2 i).choose_spec, (y.2 i).choose_spec]
    exact congrArg _ (congrFun e i)
  exact h.countable

/-- **The group `G_n`.** -/
def ratMotions (n : ℕ) : Subgroup (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)) where
  carrier := {s | s ∈ directMotions _ ∧ ∀ x, s x ∈ ratPoints (Fin n) ↔ x ∈ ratPoints (Fin n)}
  one_mem' := ⟨one_mem _, fun _ => Iff.rfl⟩
  mul_mem' := fun {s t} hs ht => ⟨mul_mem hs.1 ht.1, fun x => (hs.2 (t x)).trans (ht.2 x)⟩
  inv_mem' := fun {s} hs => ⟨inv_mem hs.1, fun x => by
    rw [← hs.2 (s⁻¹ x)]
    change s (s.symm x) ∈ _ ↔ _
    rw [IsometryEquiv.apply_symm_apply]⟩

theorem ratMotions_le_direct (n : ℕ) : ratMotions n ≤ directMotions _ := fun _ hs => hs.1

/-- Rational motions act on the rational points. -/
instance ratAction (n : ℕ) : MulAction (ratMotions n) (ratPoints (Fin n)) where
  smul s x := ⟨s.1 x.1, (s.2.2 x.1).2 x.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem ratAction_coe {n : ℕ} (s : ratMotions n) (x : ratPoints (Fin n)) :
    ((s • x : ratPoints (Fin n)) : EuclideanSpace ℝ (Fin n)) = s • (x : EuclideanSpace ℝ (Fin n)) := rfl

instance (n : ℕ) : ContinuousConstSMul (ratMotions n) (ratPoints (Fin n)) :=
  ⟨fun s => (s.1.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- A linear isometry with a rational matrix, as a rational motion. -/
theorem mem_ratMotions_of_eq {n : ℕ} {s : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)}
    {ρ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin n)}
    (h : ∀ x, s x = ρ x + v) (hρ : detOf ρ = 1) (h1 : ∀ x ∈ ratPoints (Fin n), ρ x ∈ ratPoints (Fin n))
    (h2 : ∀ x ∈ ratPoints (Fin n), ρ.symm x ∈ ratPoints (Fin n)) (hv : v ∈ ratPoints (Fin n)) : s ∈ ratMotions n := by
  refine ⟨mem_directMotions_of_eq h hρ, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · rw [h] at hx
    have h3 := h2 _ (ratPoints_sub hx hv)
    rwa [add_sub_cancel_right, LinearIsometryEquiv.symm_apply_apply] at h3
  · rw [h]
    exact ratPoints_add (h1 x hx) hv

end Points

section Traces

variable {ι : Type*} [Fintype ι]

/-- The trace of a ball on the rational points is clopen if the square of the radius is irrational. -/
theorem isClopen_trace_ball {c : EuclideanSpace ℝ ι} (hc : c ∈ ratPoints ι) {ρ : ℝ}
    (h : Irrational (ρ ^ 2)) : IsClopen {x : ratPoints ι | ‖(x : EuclideanSpace ℝ ι) - c‖ < ρ} := by
  have hcont : Continuous fun x : ratPoints ι => ‖(x : EuclideanSpace ℝ ι) - c‖ := by fun_prop
  refine ⟨?_, isOpen_lt hcont continuous_const⟩
  have h1 : {x : ratPoints ι | ‖(x : EuclideanSpace ℝ ι) - c‖ < ρ} =
      {x : ratPoints ι | ‖(x : EuclideanSpace ℝ ι) - c‖ ≤ ρ} := by
    ext x
    rw [Set.mem_setOf_eq, Set.mem_setOf_eq]
    refine ⟨fun hx => le_of_lt hx, fun hx => lt_of_le_of_ne hx fun e => ?_⟩
    obtain ⟨q, hq⟩ := ratPoints_norm_sq (ratPoints_sub x.2 hc)
    rw [e] at hq
    exact h ⟨q, hq.symm⟩
  rw [h1]
  exact isClosed_le hcont continuous_const

/-- The same for the complement of a ball. -/
theorem isClopen_trace_shell {y : ℝ} (h : Irrational y) :
    IsClopen {x : ratPoints ι | y < ‖(x : EuclideanSpace ℝ ι)‖ ^ 2} := by
  have hcont : Continuous fun x : ratPoints ι => ‖(x : EuclideanSpace ℝ ι)‖ ^ 2 := by fun_prop
  refine ⟨?_, isOpen_lt continuous_const hcont⟩
  have h1 : {x : ratPoints ι | y < ‖(x : EuclideanSpace ℝ ι)‖ ^ 2} =
      {x : ratPoints ι | y ≤ ‖(x : EuclideanSpace ℝ ι)‖ ^ 2} := by
    ext x
    rw [Set.mem_setOf_eq, Set.mem_setOf_eq]
    refine ⟨fun hx => le_of_lt hx, fun hx => lt_of_le_of_ne hx fun e => ?_⟩
    obtain ⟨q, hq⟩ := ratPoints_norm_sq x.2
    exact h ⟨q, by rw [e, hq]⟩
  rw [h1]
  exact isClosed_le continuous_const hcont

/-- The trace of a set `‖b x - x‖ < A`. -/
theorem isClopen_trace_axis {b : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι} (hb : ∀ x ∈ ratPoints ι, b x ∈ ratPoints ι)
    {A : ℝ} (h : Irrational (A ^ 2)) : IsClopen {x : ratPoints ι | ‖b x - x‖ < A} := by
  have hcont : Continuous fun x : ratPoints ι => ‖b (x : EuclideanSpace ℝ ι) - x‖ := by
    exact ((b.continuous.comp continuous_subtype_val).sub continuous_subtype_val).norm
  refine ⟨?_, isOpen_lt hcont continuous_const⟩
  have h1 : {x : ratPoints ι | ‖b (x : EuclideanSpace ℝ ι) - x‖ < A} =
      {x : ratPoints ι | ‖b (x : EuclideanSpace ℝ ι) - x‖ ≤ A} := by
    ext x
    rw [Set.mem_setOf_eq, Set.mem_setOf_eq]
    refine ⟨fun hx => le_of_lt hx, fun hx => lt_of_le_of_ne hx fun e => ?_⟩
    obtain ⟨q, hq⟩ := ratPoints_norm_sq (ratPoints_sub (hb x x.2) x.2)
    rw [e] at hq
    exact h ⟨q, hq.symm⟩
  rw [h1]
  exact isClosed_le hcont continuous_const

/-- The trace of the ball itself. Here it is enough that no rational point lies on the sphere. -/
theorem isClopen_trace_sphere {r : ℝ} (h : ∀ x ∈ ratPoints ι, ‖x‖ ≠ r) :
    IsClopen {x : ratPoints ι | ‖(x : EuclideanSpace ℝ ι)‖ < r} := by
  have hcont : Continuous fun x : ratPoints ι => ‖(x : EuclideanSpace ℝ ι)‖ := by fun_prop
  refine ⟨?_, isOpen_lt hcont continuous_const⟩
  have h1 : {x : ratPoints ι | ‖(x : EuclideanSpace ℝ ι)‖ < r} = {x : ratPoints ι | ‖(x : EuclideanSpace ℝ ι)‖ ≤ r} := by
    ext x
    rw [Set.mem_setOf_eq, Set.mem_setOf_eq]
    exact ⟨fun hx => le_of_lt hx, fun hx => lt_of_le_of_ne hx (h x x.2)⟩
  rw [h1]
  exact isClosed_le hcont continuous_const

end Traces

end Paper4
