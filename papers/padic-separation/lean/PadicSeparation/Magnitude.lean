import PadicSeparation.Pairs
import PadicSeparation.Vandermonde
import PadicSeparation.Mahler

/-! §3.1. Ordinary size of the integral resultant witness. -/
noncomputable section
open Polynomial Finset
namespace PadicSeparation

theorem det_formula {F : ℂ[X]} (d : 1 ≤ F.natDegree) {x : Fin F.natDegree → ℂ}
    (e : F.roots = univ.val.map x) :
    ‖witness F‖ = ‖F.leadingCoeff‖^(2*F.natDegree) * ‖(Matrix.vandermonde x).det‖^2 := by
  rw [witness,resultant_eq_prod_eval _ _ _ (natDegree_derivative_le F) (IsAlgClosed.splits F),
    e,Multiset.map_map,← prod_eq_multiset_prod,norm_mul,norm_mul,norm_pow,norm_prod]
  simp_rw [Function.comp_apply,root_product e,norm_mul,norm_prod]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,norm_pair_product,
    ← mul_assoc,← mul_assoc,← pow_succ',Nat.sub_add_cancel d,← pow_add,two_mul]

end PadicSeparation
