import PadicSeparation.Specialize
import PadicSeparation.Magnitude

/-! §3.1. The sharp discriminant estimate, including leading coefficients. -/
noncomputable section
open Polynomial Finset
namespace PadicSeparation

theorem discr_det {F : ℂ[X]} (d : 1 ≤ F.natDegree) {x : Fin F.natDegree → ℂ}
    (e : F.roots = univ.val.map x) :
    ‖F.discr‖ =
      ‖F.leadingCoeff‖^(2*(F.natDegree-1)) * ‖(Matrix.vandermonde x).det‖^2 := by
  have nz : F.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr fun h => by simp [h] at d
  have h := det_formula d e
  rw [witness,resultant_deriv (natDegree_pos_iff_degree_pos.mp d),
    norm_mul,norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr nz))
  rw [← mul_assoc,← pow_add,show 2+2*(F.natDegree-1)=2*F.natDegree by omega,
    ← h,sq,mul_assoc]

theorem discr_bound {F : ℂ[X]} (d : 1 ≤ F.natDegree) :
    ‖F.discr‖ ≤ (F.natDegree:ℝ)^F.natDegree * F.mahlerMeasure^(2*(F.natDegree-1)) := by
  obtain ⟨x,e⟩ := roots_list F
  rw [discr_det d e,mahlerMeasure_eq_leadingCoeff_mul_prod_roots,e,Multiset.map_map,
    ← prod_eq_multiset_prod,mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (vandermonde_bound d x) (by positivity)

theorem discr_abs {F : ℤ[X]} (d : 1 ≤ F.natDegree) :
    |(↑F.discr:ℝ)| ≤ (F.natDegree:ℝ)^F.natDegree * (M F)^(2*(F.natDegree-1)) := by
  have inj : Function.Injective (algebraMap ℤ ℂ) := by intro x y; simp
  have h := discr_bound (F := F.map (algebraMap ℤ ℂ))
    (by rwa [natDegree_map_eq_of_injective inj])
  rw [discr_int F d,natDegree_map_eq_of_injective inj,algebraMap_int_eq,
    Int.coe_castRingHom,Complex.norm_intCast] at h
  exact h

theorem discr_ne {F : ℤ[X]} (irr : Irreducible F) (d : 1 ≤ F.natDegree) :
    F.discr ≠ 0 := by
  have h := witness_ne irr d
  rw [witness,resultant_deriv (natDegree_pos_iff_degree_pos.mp d)] at h
  intro z
  simp [z] at h

end PadicSeparation
