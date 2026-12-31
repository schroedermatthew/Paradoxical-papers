import LampQueries.Words
import LampSpeed.PhaseBernoulli
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # §§1–2. The left action and propagation of exceptional sets -/
open LampSpeed.Phase MeasureTheory
open scoped Classical
noncomputable section
namespace LampQueries

abbrev X := W → Bool
abbrev ν := coins W
def act (g : W) (x : X) (i : W) := x (g⁻¹*i)

theorem preserves (g : W) : MeasurePreserving (act g) ν ν :=
  ⟨measurable_pi_iff.mpr fun _ => measurable_pi_apply _,
    Measure.map_infinitePi_infinitePi_of_inj (f := fun i => g⁻¹*i) (mul_right_injective _)⟩

theorem move_mul (g h : W) (x : X) : act (g*h) x = act g (act h x) := by
  ext i
  simp [act,mul_assoc]

@[simp] theorem move_one (x : X) : act 1 x = x := by
  ext i
  simp [act]

theorem pull (g : W) {B : Set X} (m : MeasurableSet B) :
    ν.real (act g ⁻¹' B) = ν.real B :=
  congrArg ENNReal.toReal ((preserves g).measure_preimage m.nullMeasurableSet)

theorem pull_le (g : W) (B : Set X) : ν.real (act g ⁻¹' B) ≤ ν.real B := by
  exact ENNReal.toReal_mono (measure_ne_top _ _) ((preserves g).measure_preimage_le B)

def T (j : ℤ) : W := ⟨0,j⟩

theorem T_power (n : ℕ) : t^n = T n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ,ih]
    apply Lamp.ext <;> simp [mul_lamps,T,t]

theorem lamp_word (j k : ℕ) : t^j * a^k * (t^j)⁻¹ = lampMove j k := by
  have inv : (T j)⁻¹ = T (-j) := by
    symm
    apply eq_inv_of_mul_eq_one_right
    apply Lamp.ext <;> simp [T,mul_lamps]
  rw [T_power,inv]
  apply Lamp.ext
  · ext i
    by_cases hi : i = j
    · subst i
      rw [mul_lamps,mul_lamps,pow_lamps (a := a) (by rfl)]
      simp [T,a,lampMove]
    · have hd : -(j:ℤ)+i ≠ 0 := by omega
      rw [mul_lamps,mul_lamps,pow_lamps (a := a) (by rfl)]
      simp [T,a,lampMove,hd,hi,Finsupp.single_eq_of_ne]
  · simp [mul_height,pow_height,T,a,lampMove]

end LampQueries
