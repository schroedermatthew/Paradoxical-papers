import PadicSeparation.Valuation
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! §3. The leading coefficient times the resultant is nonzero for irreducible F.
This product also yields the Vandermonde formula before cancellation. -/
noncomputable section
open Polynomial
namespace PadicSeparation
section
variable {R : Type} [CommRing R] [IsDomain R] [CharZero R]

def witness (F : R[X]) := F.leadingCoeff *
  F.resultant F.derivative F.natDegree (F.natDegree-1)

omit [IsDomain R] in
theorem witness_map (F : ℤ[X]) :
    witness (F.map (algebraMap ℤ R)) = algebraMap ℤ R (witness F) := by
  have inj : Function.Injective (algebraMap ℤ R) := by
    intro x y
    simp
  unfold witness
  rw [derivative_map,leadingCoeff,natDegree_map_eq_of_injective inj,coeff_map,
    resultant_map_map,map_mul]
  rfl

end

theorem witness_ne {F : ℤ[X]} (h : Irreducible F) (d : 1 ≤ F.natDegree) :
    witness F ≠ 0 := by
  have irr : Irreducible (F.map (algebraMap ℤ ℚ)) :=
    (h.isPrimitive (by omega)).irreducible_iff_irreducible_map_fraction_map.mp h
  intro z
  have eq := witness_map (R := ℚ) F
  rw [z,map_zero,witness] at eq
  have t := (mul_eq_zero.mp eq).resolve_left (leadingCoeff_ne_zero.mpr irr.ne_zero)
  rw [← natDegree_derivative] at t
  exact (resultant_eq_zero_iff.mp t).2 irr.separable

end PadicSeparation
