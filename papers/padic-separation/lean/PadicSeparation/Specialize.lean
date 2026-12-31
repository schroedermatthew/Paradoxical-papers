import PadicSeparation.Resultants

/-! §3.1. Specialization of the discriminant in the constant term. -/
noncomputable section
open Polynomial
namespace PadicSeparation
variable {R S : Type} [CommRing R] [CommRing S] [IsDomain S]

theorem discr_map_same (f : R →+* S) {F : R[X]} (d : 1 ≤ F.natDegree)
    (same : (F.map f).natDegree = F.natDegree) :
    (F.map f).discr = f F.discr := by
  have nz := leadingCoeff_ne_zero.mpr (show F.map f ≠ 0 from
    fun e => by rw [e,natDegree_zero] at same; omega)
  have eq := resultant_deriv (f := F.map f)
    (natDegree_pos_iff_degree_pos.mp (by omega))
  have left := mul_ne_zero (pow_ne_zero (F.natDegree * (F.natDegree-1) / 2)
    (neg_ne_zero.mpr (one_ne_zero' S))) nz
  apply mul_left_cancel₀ left
  rw [same,derivative_map,resultant_map_map,
    resultant_deriv (natDegree_pos_iff_degree_pos.mp d),
    map_mul,map_mul,map_pow,map_neg,map_one] at eq
  unfold leadingCoeff at eq ⊢
  rw [same,coeff_map] at eq ⊢
  exact eq.symm

variable [IsDomain R]

theorem discr_int (F : ℤ[X]) (d : 1 ≤ F.natDegree) [CharZero R] :
    (F.map (algebraMap ℤ R)).discr = algebraMap ℤ R F.discr := by
  apply discr_map_same _ d
  exact natDegree_map_eq_of_injective (by intro x y; simp) _

theorem discr_specialize (F : R[X]) (d : 1 ≤ F.natDegree) (c : R) :
    c ∣ F.discr - (F-C c).discr := by
  let H : R[X][X] := F.map C - C X
  have hd : H.natDegree = F.natDegree := by
    unfold H
    rw [natDegree_sub_C,natDegree_map_eq_of_injective C_injective]
  have at_c (a : R) : eval a H.discr = (F-C a).discr := by
    have e : H.map (evalRingHom a) = F - C a := by
      simp [H,Polynomial.map_map]
      ext i
      simp
    have eq := discr_map_same (F := H) (evalRingHom a) (by omega)
      (by rw [e,natDegree_sub_C,hd])
    rw [e] at eq
    exact eq.symm
  obtain ⟨P,h⟩ := X_sub_C_dvd_sub_C_eval (p := H.discr) (a := 0)
  have t := congrArg (eval c) h
  rw [eval_sub,eval_C,at_c,at_c,map_zero,sub_zero,eval_mul,eval_sub,eval_zero,
    eval_X,sub_zero] at t
  exact (dvd_sub_comm).mp ⟨_,t⟩

end PadicSeparation