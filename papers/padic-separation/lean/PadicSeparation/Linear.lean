import PadicSeparation.DiscRoot

/-! §3.2. At a linear primitive polynomial either the value or the derivative is a unit. -/
noncomputable section
open Polynomial
namespace PadicSeparation
variable {p : ℕ} [hp : Fact p.Prime]

theorem linear_unit {F : ℤ[X]} (irr : Irreducible F) (d : F.natDegree = 1)
    (x : ℤ_[p]) (non : ¬ IsUnit (F.aeval x)) : IsUnit (F.derivative.aeval x) := by
  by_contra h
  have lin := eq_X_add_C_of_natDegree_le_one d.le
  rw [lin] at non h
  simp only [derivative_C,derivative_mul,zero_mul,derivative_X,mul_one,
    zero_add,add_zero,map_add,map_mul,aeval_X,aeval_C,algebraMap_int_eq,
    Int.coe_castRingHom,PadicInt.not_isUnit_iff] at non h
  have a := (PadicInt.norm_lt_one_iff_dvd _).mp h
  have b := (PadicInt.norm_lt_one_iff_dvd _).mp non
  have c := dvd_sub b (dvd_mul_of_dvd_left a x)
  rw [add_sub_cancel_left] at c
  apply (Nat.prime_iff_prime_int.mp hp.out).not_isUnit
  apply isPrimitive_iff_isUnit_of_C_dvd.mp (irr.isPrimitive (by omega))
  rw [C_dvd_iff_dvd_coeff]
  intro i
  match i with
  | 0 => exact (PadicInt.norm_int_lt_one_iff_dvd _).mp ((PadicInt.norm_lt_one_iff_dvd _).mpr c)
  | 1 => exact (PadicInt.norm_int_lt_one_iff_dvd _).mp h
  | i+2 => rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact dvd_zero _

theorem integral_congruence {F : ℤ[X]} (irr : Irreducible F)
    (d : 1 ≤ F.natDegree) (x : ℤ_[p]) :
    ∃ t : ℤ_[p], F.aeval x ∣ (F.discr:ℤ_[p]) - (F.derivative.aeval x)^2 * t := by
  rcases d.eq_or_lt with e|e
  · by_cases u : IsUnit (F.aeval x)
    · exact ⟨0,u.dvd⟩
    obtain ⟨t,ht⟩ := isUnit_iff_dvd_one.mp ((linear_unit irr e.symm x u).pow 2)
    have deg : F.degree = 1 := by
      rw [← Nat.cast_one,degree_eq_iff_natDegree_eq_of_pos one_pos]
      exact e.symm
    exact ⟨t,by rw [discr_of_degree_eq_one deg,Int.cast_one,← ht,sub_self]; exact dvd_zero _⟩
  have inj : Function.Injective (algebraMap ℤ ℤ_[p]) := by intro a b; simp
  obtain ⟨G,_,h⟩ := discr_congruence (F.map (algebraMap ℤ ℤ_[p]))
    (by rw [natDegree_map_eq_of_injective inj]; omega) x
  rw [discr_int F d,derivative_map,eval_map_algebraMap,eval_map_algebraMap] at h
  exact ⟨_,h⟩

end PadicSeparation
