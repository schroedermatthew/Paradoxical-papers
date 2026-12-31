import LampQueries.Coefficients
import LampQueries.Tree

/-! # §4. Charging a Walsh product on its first queried address -/
open Finset
open scoped Classical
noncomputable section
namespace LampQueries.Walsh

variable (w : Sample → ℝ) (S : Finset Sample)

def score (f : X → ℂ) := ∑ i ∈ S, ‖coeff f i.val‖ * w i

def charge (d : W → ℝ) := ∑ i ∈ S, w i ^ 2 * ∑ x ∈ i.val, d x

theorem charge_mono {A : Finset Sample} (sub : A ⊆ S) {d : W → ℝ} (pos : ∀ j, 0 ≤ d j) :
    charge w A d ≤ charge w S d :=
  sum_le_sum_of_subset_of_nonneg sub fun _ _ _ =>
    mul_nonneg (sq_nonneg _) (sum_nonneg fun j _ => pos j)

theorem split_charge (j : W) (d e : W → ℝ) :
    charge w S (visits j d e) =
      (∑ i ∈ S with j ∈ i.val, w i^2) + (charge w S d + charge w S e)/2 := by
  unfold charge visits
  rw [sum_filter,← sum_add_distrib,sum_div,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_add_distrib,← sum_div,sum_add_distrib,sum_ite_eq']
  split <;> ring

theorem score_sq {F : Finset W} {f : X → ℂ} (loc : Reads F f)
    (unit : ∀ x, ‖f x‖ = 1) : score w S f ^ 2 ≤ ∑ i ∈ S, w i^2 := by
  have a := sum_mul_sq_le_sq_mul_sq S (fun i => ‖coeff f i.val‖) w
  exact a.trans (mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) (bessel loc unit S))

theorem combine {A B C R T U q : ℝ} (p : 0 ≤ q)
    (a : A^2 ≤ R) (b : B^2 ≤ q*T) (c : C^2 ≤ q*U) (t : 0 ≤ T) (u : 0 ≤ U) :
    (A+(B+C)/2)^2 ≤ (q+1)*(R+(T+U)/2) := by
  rcases p.eq_or_lt with e|e
  · subst q
    have l : B = 0 := by nlinarith
    have r : C = 0 := by nlinarith
    rw [l,r]
    linarith
  have h : ((B+C)/2)^2 ≤ q*((T+U)/2) := by linarith [sq_nonneg (B-C)]
  apply le_of_mul_le_mul_left _ e
  have k := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left a p) h)
    (show 0 ≤ q+1 by linarith)
  linarith [sq_nonneg (q*A-(B+C)/2)]

end LampQueries.Walsh
