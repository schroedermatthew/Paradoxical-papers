import LampQueries.Split
import LampQueries.Weights

/-! # §4. The decision-tree estimate by induction on its branches

For an arbitrary collection of nonconstant coefficients, split off all
sets hit by the first query. Bessel bounds this portion. The remaining
coefficients are averages, so the two smaller trees apply recursively.
-/
open Finset
open scoped Classical
noncomputable section
namespace LampQueries.Walsh

variable {q : ℕ} {F : Finset W} {i : W} {f g : X → ℂ} {d e : W → ℝ}
    (w : Sample → ℝ) (pos : ∀ i, 0 ≤ w i)
include pos

theorem branch_score (a : Reads (F.erase i) f) (b : Reads (F.erase i) g)
    (T : Finset Sample) (avoid : ∀ j ∈ T, i ∉ j.val) :
    score w T (branch i f g) ≤ (score w T f + score w T g)/2 := by
  unfold score
  rw [← sum_add_distrib,sum_div]
  refine sum_le_sum fun j hj => ?_
  rw [untouched a b (avoid j hj),norm_div,Complex.norm_ofNat]
  linarith [mul_le_mul_of_nonneg_right (norm_add_le (coeff f j.val) (coeff g j.val)) (pos j)]

theorem reveal (tree : Tree q F f d) (unit : ∀ x, ‖f x‖ = 1) (S : Finset Sample) :
    score w S f ^ 2 ≤ q * charge w S d := by
  induction tree generalizing S with
  | leaf q F z =>
    have zero (j : Sample) : coeff (fun _ => z) j.val = 0 :=
      absent (F := ∅) (fun _ _ _ => rfl) (fun p => j.property.ne_empty
        (Finset.Subset.antisymm p (empty_subset _)))
    simp [score,zero,charge]
  | @ask q F i f g d e hi a b l r =>
    let A := S.filter fun j => i ∈ j.val
    let B := S.filter fun j => i ∉ j.val
    have bound : score w S (branch i f g) ≤ score w A (branch i f g) +
        (score w B f + score w B g)/2 := by
      have parts : score w A (branch i f g) + score w B (branch i f g) =
          score w S (branch i f g) := sum_filter_add_sum_filter_not S (fun j => i ∈ j.val) _
      rw [← parts]
      exact add_le_add le_rfl (branch_score w pos a.localize b.localize B fun _ m =>
        (mem_filter.mp m).2)
    have ul (x) : ‖f x‖ = 1 := by
      have h := unit (Function.update x i false)
      rw [branch,Function.update_self,ite_eq_right Bool.false_ne_true] at h
      rwa [a.localize _ x (fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _)] at h
    have ur (x) : ‖g x‖ = 1 := by
      have h := unit (Function.update x i true)
      rw [branch,Function.update_self,ite_eq_left rfl] at h
      rwa [b.localize _ x (fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _)] at h
    have le : B ⊆ S := filter_subset _ _
    have lc := (l ul B).trans (mul_le_mul_of_nonneg_left
      (charge_mono w S le a.bounds.1) (Nat.cast_nonneg _))
    have rc := (r ur B).trans (mul_le_mul_of_nonneg_left
      (charge_mono w S le b.bounds.1) (Nat.cast_nonneg _))
    rw [split_charge,Nat.cast_succ]
    refine (pow_le_pow_left₀ (sum_nonneg (fun j _ =>
      mul_nonneg (norm_nonneg _) (pos j))) bound 2).trans ?_
    exact combine (Nat.cast_nonneg q) (score_sq w A (Tree.ask hi a b).localize unit) lc rc
      (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sum_nonneg fun j _ => a.bounds.1 j))
      (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sum_nonneg fun j _ => b.bounds.1 j))

end LampQueries.Walsh
