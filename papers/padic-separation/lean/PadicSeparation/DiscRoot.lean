import PadicSeparation.Specialize
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! §3.1. The discriminant of a polynomial with a specified root. -/
noncomputable section
open Polynomial
namespace PadicSeparation

section Closed
open scoped Classical
variable {k : Type} [Field k]

/-- The product of all ordered differences of the listed roots. -/
def differences (S : Multiset k) : k :=
  (S.map fun a => ((S.erase a).map fun b => a-b).prod).prod

theorem differences_cons (x : k) (S : Multiset k) :
    differences (x ::ₘ S) = (-1)^S.card * ((S.map fun b => x-b).prod)^2 * differences S := by
  have e : (S.map fun a => (((x ::ₘ S).erase a).map fun b => a-b).prod) =
      S.map fun a => (-1) * (x-a) * ((S.erase a).map fun b => a-b).prod := by
    apply Multiset.map_congr rfl
    intro a ha
    rw [Multiset.erase_cons_tail_of_mem ha,Multiset.map_cons,Multiset.prod_cons]
    ring
  rw [differences,Multiset.map_cons,Multiset.prod_cons,Multiset.erase_cons_head,e,
    Multiset.prod_map_mul,Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate]
  unfold differences
  ring

variable [IsAlgClosed k]

/-- The discriminant as a product over the roots, with the sign from ordering pairs. -/
theorem discr_differences (F : k[X]) (d : 1 ≤ F.natDegree) :
    (-1)^(F.natDegree*(F.natDegree-1)/2) * F.discr =
      F.leadingCoeff^(2*(F.natDegree-1)) * differences F.roots := by
  have ne : F ≠ 0 := by rintro rfl; simp at d
  have nz := leadingCoeff_ne_zero.mpr ne
  have h := resultant_deriv (f := F) (natDegree_pos_iff_degree_pos.mp d)
  have value (a) (ha : a ∈ F.roots) : F.derivative.eval a =
      F.leadingCoeff * ((F.roots.erase a).map fun b => a-b).prod := by
    have pol := congrArg (fun Q : k[X] => eval a Q.derivative)
      (IsAlgClosed.splits F).eq_prod_roots
    rw [pol,derivative_C_mul,eval_mul,eval_C,eval_multiset_prod_X_sub_C_derivative ha]
  rw [resultant_eq_prod_eval _ _ _ (natDegree_derivative_le F) (IsAlgClosed.splits F),
    Multiset.map_congr rfl value,Multiset.prod_map_mul,Multiset.map_const',
    Multiset.prod_replicate,← (IsAlgClosed.splits F).natDegree_eq_card_roots] at h
  apply mul_left_cancel₀ nz
  change _ = _ * (_ * (F.roots.map fun a => ((F.roots.erase a).map fun b => a-b).prod).prod)
  have pw : F.leadingCoeff^(F.natDegree-1) * F.leadingCoeff^F.natDegree =
      F.leadingCoeff * F.leadingCoeff^(2*(F.natDegree-1)) := by
    rw [← pow_add,← pow_succ']
    congr 1
    omega
  rw [← mul_assoc _ (F.leadingCoeff^_),← pw,mul_assoc,h]
  ring

/-- Adjoining the root x multiplies the product of the differences by G(x)². -/
theorem discr_root_closed (x : k) (G : k[X]) (h : G.natDegree ≠ 0) :
    ((X-C x)*G).discr = (eval x G)^2 * G.discr := by
  have ne : G ≠ 0 := fun e => h (by simp [e])
  have d : ((X-C x)*G).natDegree = G.natDegree+1 := by
    rw [natDegree_mul (X_sub_C_ne_zero x) ne,natDegree_X_sub_C,add_comm]
  have a := discr_differences ((X-C x)*G) (by omega)
  have b := discr_differences G (by omega)
  have ex : (G.natDegree+1)*G.natDegree/2 =
      G.natDegree + G.natDegree*(G.natDegree-1)/2 := by
    have eq : (G.natDegree+1)*G.natDegree =
        G.natDegree*2 + G.natDegree*(G.natDegree-1) := by
      obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero h
      rw [hm,Nat.succ_eq_add_one,Nat.add_sub_cancel]
      ring
    omega
  rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero x) ne),roots_X_sub_C,Multiset.singleton_add,
    differences_cons,← (IsAlgClosed.splits G).natDegree_eq_card_roots,d,Nat.add_sub_cancel,
    leadingCoeff_mul,leadingCoeff_X_sub_C,one_mul,ex,pow_add] at a
  have v : eval x G = G.leadingCoeff * (G.roots.map fun b => x-b).prod :=
    (IsAlgClosed.splits G).eval_eq_prod_roots x
  apply mul_left_cancel₀ (pow_ne_zero (G.natDegree + G.natDegree*(G.natDegree-1)/2)
    (neg_ne_zero.mpr (one_ne_zero' k)))
  rw [pow_add,a,v]
  have pw : G.leadingCoeff^(2*G.natDegree) =
      G.leadingCoeff^2 * G.leadingCoeff^(2*(G.natDegree-1)) := by
    rw [← pow_add]
    congr 1
    omega
  rw [pw]
  linear_combination (-(-1)^G.natDegree * G.leadingCoeff^2 *
    ((G.roots.map fun b => x-b).prod)^2) * b

end Closed

variable {R : Type} [CommRing R] [IsDomain R] [CharZero R]

omit [CharZero R] in
/-- Compare the two discriminants over an algebraic closure. -/
theorem discr_root (x : R) (G : R[X]) (h : G.natDegree ≠ 0) :
    ((X-C x)*G).discr = (eval x G)^2 * G.discr := by
  let f := (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))).comp
    (algebraMap R (FractionRing R))
  have inj : Function.Injective f := (algebraMap (FractionRing R) _).injective.comp
    (IsFractionRing.injective R (FractionRing R))
  have ne : G ≠ 0 := fun e => h (by simp [e])
  have d : ((X-C x)*G).natDegree = G.natDegree+1 := by
    rw [natDegree_mul (X_sub_C_ne_zero x) ne,natDegree_X_sub_C,add_comm]
  apply inj
  rw [map_mul,map_pow,← discr_map_same f (by omega) (natDegree_map_eq_of_injective inj _),
    ← discr_map_same f (F := G) (by omega) (natDegree_map_eq_of_injective inj _),
    Polynomial.map_mul,Polynomial.map_sub,map_X,map_C,← eval_map_apply]
  exact discr_root_closed _ _ (by rwa [natDegree_map_eq_of_injective inj])

theorem discr_congruence (F : R[X]) (d : 2 ≤ F.natDegree) (x : R) :
    ∃ G : R[X], F-C (F.eval x) = (X-C x)*G ∧
      F.eval x ∣ F.discr - (F.derivative.eval x)^2 * G.discr := by
  obtain ⟨G,e⟩ := X_sub_C_dvd_sub_C_eval (p := F) (a := x)
  have h := discr_specialize F (by omega) (F.eval x)
  have gd := natDegree_mul_le (p := X-C x) (q := G)
  rw [← e,natDegree_sub_C,natDegree_X_sub_C] at gd
  rw [e,discr_root x G (by omega)] at h
  have l := congrArg (fun P : R[X] => eval x (derivative P)) e
  simp only [derivative_sub,derivative_C,sub_zero,derivative_mul,derivative_X,one_mul,
    eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero] at l
  exact ⟨G,e,by rwa [l]⟩

end PadicSeparation
