import Mathlib.Algebra.Polynomial.Basis
import Mathlib.RingTheory.Localization.Integral
import Mathlib.NumberTheory.Transcendental.Lindemann.Basic
import Paper8.SolenoidSimultaneous

/-! A concrete sequence for the second example, with 1 and its entries
linearly independent over the rationals. -/

open Polynomial
namespace Paper8.Solenoid

theorem powers_independent {t : ℝ} (ht : Transcendental ℚ t) :
    Independent (fun n => t^(n+1)) := by
  let e : Option ℕ → ℕ := fun i => i.elim 0 Nat.succ
  have inj : Function.Injective e := by
    rintro (_|a) (_|b) h <;> simp_all [e]
  have li := (basisMonomials ℚ).linearIndependent.map' (aeval t).toLinearMap
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp ht))
  have eq : (fun j : Option ℕ => j.elim (1:ℝ) (fun n => t^(n+1))) =
      ((aeval t).toLinearMap ∘ (basisMonomials ℚ)) ∘ e := by
    funext i
    cases i <;> simp [e,coe_basisMonomials,← C_mul_X_pow_eq_monomial]
  rw [Independent,eq]
  exact li.comp e inj

theorem pi_parameters : Independent (fun n => Real.pi^(n+1)) :=
  powers_independent fun h => Real.transcendental_pi ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr h)

end Paper8.Solenoid
