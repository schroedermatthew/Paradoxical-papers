import Paper6.FlowExterior

/-! # §7.1. Adding the prescribed values back

A prescription consists of the incident arrow values, zero elsewhere,
and the divergence of the fixed edges. Only the arrow coordinates change.
All conditions are pointwise, including those on the exceptional orbits.
-/

noncomputable section
namespace Paper6.Flow.Graph
open Finset

variable {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  {n ℓ : ℕ} {A : Graph Γ X n ℓ} {P : Set X} (D : A.Exterior P)

/-- A prescribed assignment with its residual, before filling variable slots. -/
structure Prescription where
  fixed : X → ℤ
  initial : X → Fin n → ℤ
  target : ℤ
  bound : ∀ x i, |initial x i| ≤ D.C
  blank : ∀ x i, i ∈ A.available P x → initial x i = 0
  residual : ∀ x, D.r x = target - (fixed x + ((∑ i, initial x i) -
    ∑ e ∈ A.incoming x, initial (A.source e x) e.1))

namespace Prescription
variable {D} (F : Prescription D)

/-- The unified arrow field, read at all sites. -/
def complete (bit : X → Bool) (x : X) (v : Γ) (i : Fin n) :=
  F.initial (v⁻¹ • x) i + D.row bit x v i

/-- An arrow field over x solves the equations and preserves every
nonvariable value. The fixed-edge assignment is unchanged throughout. -/
def Solves (x : X) (a : Γ → Fin n → ℤ) : Prop :=
  (∀ v i, |a v i| ≤ D.C) ∧
  (∀ v i, i ∉ A.available P (v⁻¹ • x) → a v i = F.initial (v⁻¹ • x) i) ∧
  ∀ v, F.fixed (v⁻¹ • x) + ((∑ i, a v i) -
    ∑ e ∈ A.incoming (v⁻¹ • x), a (v * e.2.val) e.1) = F.target

theorem solves (bit : X → Bool) (x : X) : F.Solves x (F.complete bit x) := by
  have off (v : Γ) (i) (hi : i ∉ A.available P (v⁻¹ • x)) :
      F.complete bit x v i = F.initial (v⁻¹ • x) i := by
    simp [complete,D.row_off bit x v i hi]
  refine ⟨?_,off,?_⟩
  · intro v i
    by_cases h : i ∈ A.available P (v⁻¹ • x)
    · rw [complete,F.blank _ _ h,zero_add]
      exact D.row_bound bit x v i
    · rw [off _ _ h]
      exact F.bound _ _
  intro v
  have h := D.row_balance bit x v
  rw [F.residual] at h
  simp only [complete,sum_add_distrib,mul_inv_rev,mul_smul,source] at h ⊢
  omega

/-- (18), completion step. A Borel equivariant choice on every input
once the compatible prescriptions and bounds from (14) are supplied. -/
theorem equation18 [MeasurableSpace X] [BorelSpace X] [ContinuousConstSMul Γ X]
    (hP : MeasurableSet P) (hr : Measurable D.r) (hf : Measurable F.initial) :
    ∃ a : X → Γ → Fin n → ℤ, Measurable a ∧
      (∀ x g v i, a (g • x) (g*v) i = a x v i) ∧ (∀ x, F.Solves x (a x)) ∧
      ∀ x v (hx : v⁻¹ • x ∉ P), a x v ((A.available P (v⁻¹ • x)).min' (D.nonempty _ hx)) = 0 := by
  let bit : X → Bool := fun _ => false
  refine ⟨F.complete bit,?_,?_,F.solves bit,?_⟩
  · have hm := D.row_measurable bit hP hr measurable_const
    refine Measurable.of_eval fun v => Measurable.of_eval fun i => ?_
    exact ((measurable_pi_apply i).comp (hf.comp (continuous_const_smul v⁻¹).measurable)).add
      ((measurable_pi_apply i).comp ((measurable_pi_apply v).comp hm))
  · intro x g v i
    simp [complete,D.row_eqv,mul_smul]
  · intro x v hx
    rw [complete,F.blank _ _ (min'_mem _ (D.nonempty _ hx)),D.row_bit bit x v hx]
    simp [bit]

/-- Every assignment of bits on the exterior of one orbit extends.
Freeness makes an arbitrary function of v a function of the translated input. -/
theorem arbitrary_bits (hf : Paper1.IsFreeAction Γ X) (x : X) (bits : Γ → Bool) :
    ∃ a : Γ → Fin n → ℤ, F.Solves x a ∧
      ∀ v (hx : v⁻¹ • x ∉ P), a v ((A.available P (v⁻¹ • x)).min' (D.nonempty _ hx)) =
        (bits v).toNat := by
  let t := fun v : Γ => v⁻¹ • x
  have ht : Function.Injective t := by
    intro v w h
    have eq : (v * w⁻¹) • x = x := by rw [mul_smul,← show v⁻¹ • x = w⁻¹ • x from h,smul_inv_smul]
    exact mul_inv_eq_one.mp (hf _ _ eq)
  let bit := Function.extend t bits (fun _ => false)
  refine ⟨_,F.solves bit x,?_⟩
  intro v hx
  have hv : bit (v⁻¹ • x) = bits v := ht.extend_apply _ _ v
  rw [complete,F.blank _ _ (min'_mem _ (D.nonempty _ hx)),zero_add,D.row_bit bit x v hx,hv]

end Prescription
end Paper6.Flow.Graph
