import LampSpeed.Lower
import Mathlib.Dynamics.Ergodic.Action.Basic

/-! §1. Opposite orientations on two invariant atoms cancel the signed
mean, even though the two maps on group elements are automorphisms. -/

open MeasureTheory Filter Set LaurentPolynomial
open LampSpeed.Strip LampSpeed.Wreath
open scoped ENNReal
noncomputable section
namespace LampSpeed.Opposite

/-- Reflect all lamp sites and reverse the sign of the height. -/
def reflect : Wreath R ≃* Wreath R where
  toFun g := ⟨invert g.lamp, -g.ht⟩
  invFun g := ⟨invert g.lamp, -g.ht⟩
  left_inv g := Wreath.ext (involutive_invert _) (neg_neg _)
  right_inv g := Wreath.ext (involutive_invert _) (neg_neg _)
  map_mul' g h := by
    apply Wreath.ext
    · change invert (g.lamp + T g.ht • h.lamp) =
        invert g.lamp + T (-g.ht) • invert h.lamp
      simp only [smul_eq_mul, map_add, map_mul, invert_T]
    · exact neg_add _ _

def code (g : Wreath R) (x : Bool) := if x then reflect g else g

lemma injective (x : Bool) : Function.Injective (fun g => code g x) := by
  cases x
  · exact Function.injective_id
  · exact reflect.injective

lemma mean_zero (g : Wreath R) : (∫ x, ((code g x).ht : ℝ) ∂uniform Bool) = 0 := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp [measureReal_def, uniform_atom, code, reflect]

local instance trivialAction : MulAction (Wreath R) Bool where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

lemma nonergodic : ¬ ErgodicSMul (Wreath R) Bool (uniform Bool) := by
  intro h
  have he := h.aeconst_of_forall_preimage_smul_ae_eq
    (measurableSet_singleton true) (fun _ => .rfl)
  rw [eventuallyEmptyOrUniv_iff] at he
  rcases he with hu | hz
  · have hz : uniform Bool ({true} : Set Bool)ᶜ = 0 := ae_iff.mp hu
    apply uniform_pos false
    exact measure_mono_null (singleton_subset_iff.mpr (by simp)) hz
  · exact uniform_pos true (measure_eq_zero_iff_ae_notMem.mpr hz)

/-- The rank-one inequality in Theorem A fails without ergodicity.
The label is constant and the labeled kernel is a singleton everywhere. -/
theorem nonergodic_example :
    ∃ (_ : MulAction (Wreath R) Bool) (μ : Measure Bool)
      (C : Wreath R → Bool → Wreath R) (ℓ : Bool → ℕ),
      IsProbabilityMeasure μ ∧ (∀ x, μ {x} = 1 / 2) ∧
      (∀ (g : Wreath R) (x : Bool), g • x = x) ∧
      (∀ g : Wreath R, MeasurePreserving (fun x : Bool => g • x) μ μ) ∧
      ¬ ErgodicSMul (Wreath R) Bool μ ∧
      (∀ g, C g false = g ∧ C g true = reflect g) ∧
      Measurable (Function.uncurry C) ∧
      (∀ g h x, C (g*h) x = C g (h • x) * C h x) ∧
      (∀ x, Function.Injective (fun g => C g x)) ∧
      Measurable ℓ ∧ (∀ x, ℓ x = 0) ∧
      (∀ x, {g | C g x = 1 ∧ ℓ (g • x) = ℓ x} = {1}) ∧
      (∀ g : Wreath R, ∀ L : Wreath R → ℕ, Integrable (fun x => (L (C g x) : ℝ)) μ) ∧
      (∀ g, (∫ x, ((C g x).ht : ℝ) ∂μ) = 0) ∧
      rank R = 1 ∧
      (rank R : ℝ) * |∫ x, ((C tau x).ht : ℝ) ∂μ| < (rank R : ℝ) := by
  refine ⟨trivialAction, uniform Bool, code, fun _ => 0, inferInstance, ?_,
    fun _ _ => rfl, fun _ => MeasurePreserving.id _, nonergodic,
    fun _ => ⟨rfl, rfl⟩, ?_, ?_, injective,
    measurable_const, fun _ => rfl, ?_, fun _ _ => Integrable.of_finite, mean_zero, ?_, ?_⟩
  · intro x
    simp [uniform_atom]
  · exact measurable_of_countable _
  · intro g h x
    change code (g*h) x = code g x * code h x
    cases x
    · rfl
    · exact map_mul reflect g h
  · intro x
    have ho : code 1 x = 1 := by simp [code]
    ext g
    exact ⟨fun h => injective x (h.1.trans ho.symm), fun h => by
      obtain rfl : g = 1 := h
      exact ⟨ho, rfl⟩⟩
  · simp [rank]
  · simp [mean_zero, rank]

end LampSpeed.Opposite
