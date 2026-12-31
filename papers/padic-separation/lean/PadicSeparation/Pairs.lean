import PadicSeparation.Resultants
import Mathlib.LinearAlgebra.Vandermonde

/-! §3.1. The product of derivative values equals a squared
Vandermonde determinant in absolute value, including multiple roots. -/
noncomputable section
open Polynomial Finset
namespace PadicSeparation

theorem roots_list (F : ℂ[X]) :
    ∃ x : Fin F.natDegree → ℂ, F.roots = univ.val.map x := by
  have h : F.natDegree = F.roots.toList.length := by
    rw [Multiset.length_toList,(IsAlgClosed.splits F).natDegree_eq_card_roots]
  rw [h]
  exact ⟨F.roots.toList.get,by rw [Fin.univ_val_map,List.ofFn_get,Multiset.coe_toList]⟩

theorem root_product {n : ℕ} {F : ℂ[X]} {x : Fin n → ℂ}
    (e : F.roots = univ.val.map x) (i : Fin n) :
    eval (x i) F.derivative = F.leadingCoeff *
      ∏ j ∈ univ.erase i, (x i-x j) := by
  classical
  have hi : x i ∈ F.roots := e.symm ▸ Multiset.mem_map.mpr ⟨i,mem_univ_val _,rfl⟩
  have erase : F.roots.erase (x i) = (univ.erase i).val.map x := by
    rw [← Multiset.cons_inj_right (x i)]
    rw [Multiset.cons_erase hi,Finset.erase_val,← Multiset.map_cons,
      Multiset.cons_erase (mem_univ_val _),e]
  have pol := congrArg (fun Q : ℂ[X] => eval (x i) Q.derivative) (IsAlgClosed.splits F).eq_prod_roots
  rw [pol,derivative_C_mul,eval_mul,eval_C,eval_multiset_prod_X_sub_C_derivative hi,erase,
    Multiset.map_map,← Finset.prod_eq_multiset_prod]
  rfl

theorem norm_pair_product {n : ℕ} (x : Fin n → ℂ) :
    (∏ i, ∏ j ∈ univ.erase i, ‖x i - x j‖) = ‖(Matrix.vandermonde x).det‖^2 := by
  let f (i j : Fin n) := if i < j then ‖x j-x i‖ else 1
  have step (i : Fin n) :
      (∏ j ∈ univ.erase i, ‖x i - x j‖) = ∏ j, f i j * f j i := by
    rw [← prod_erase_mul _ _ (mem_univ i)]
    simp only [f,lt_self_iff_false,ite_false,mul_one]
    apply prod_congr rfl
    intro j hj
    have h := (mem_erase.mp hj).1
    rcases lt_or_gt_of_ne h with g|g
    · simp [g,g.not_gt]
    simp [g,g.not_gt,norm_sub_rev (x i)]
  have v : ‖(Matrix.vandermonde x).det‖ = ∏ i, ∏ j, f i j := by
    rw [Matrix.det_vandermonde,norm_prod]
    apply prod_congr rfl
    intro i _
    rw [norm_prod,show Ioi i = univ.filter (i < ·) by ext j; simp,prod_filter]
  simp_rw [step,prod_mul_distrib]
  rw [v,sq,prod_comm (f := fun i j => f j i)]

end PadicSeparation
