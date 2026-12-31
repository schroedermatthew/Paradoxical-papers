import LampDimension.Residues

/-! # §6.1. Averaging the entire optimal line list loses the height -/

open Finset
namespace LampDimension

theorem line_average {P : ℕ} (p : 0 < P) (u : ℤ) :
    (∑ i : Fin P, (residue P u i : ℝ)) / P = ((P:ℝ)-1)/2 := by
  let e := Equiv.ofBijective _ (residue_bij p u)
  have eq (i : Fin P) : (residue P u i : ℝ) = ((e i).val : ℝ) := by
    change _ = (((residue P u i).toNat : ℕ) : ℝ)
    exact_mod_cast (Int.toNat_of_nonneg (residue_range p i u).1).symm
  simp_rw [eq]
  rw [Equiv.sum_comp e (fun i => (i.val : ℝ))]
  have rev := Equiv.sum_comp (Fin.revPerm (n := P)) (fun i => (i.val : ℝ))
  have b : (∑ i : Fin P, ((Fin.revPerm i).val + (i.val : ℝ))) = (P:ℝ)*(P-1) := by
    trans ∑ _ : Fin P, ((P:ℝ)-1)
    · refine sum_congr rfl fun i _ => ?_
      have h : (Fin.revPerm i).val + i.val + 1 = P := by
        change P - (i.val+1) + i.val + 1 = P
        omega
      rw [eq_sub_iff_add_eq]
      exact_mod_cast h
    simp [mul_sub]
  rw [sum_add_distrib,rev] at b
  rw [div_eq_iff (by positivity)]
  linarith

end LampDimension
