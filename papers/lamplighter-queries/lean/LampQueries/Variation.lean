import LampQueries.Consequences
import Mathlib.Analysis.Complex.Basic

/-! # §2. From the Parseval estimates to spectral variation -/

open Finset
open scoped Classical
noncomputable section
namespace LampQueries

/-- Two coefficient arrays on the union of their finite supports.
The empty-set term has been removed from both arrays. -/
theorem variation {β : Type} (T : Finset β) (b c : β → ℂ) {V : ℝ}
    (v : 0.99 ≤ V) (sb : ∑ i ∈ T, ‖b i‖^2 = V) (sc : ∑ i ∈ T, ‖c i‖^2 = V)
    (move : ∑ i ∈ T, ‖b i - c i‖^2 ≤ 7/128) :
    ∑ i ∈ T, |‖b i‖^2 - ‖c i‖^2| < 2*V*0.236 := by
  let f := fun i => ‖b i - c i‖
  let g := fun i => ‖b i‖ + ‖c i‖
  have small : ∑ i ∈ T, g i ^ 2 ≤ 4*V := by
    apply le_trans (b := ∑ i ∈ T, 2 * (‖b i‖^2 + ‖c i‖^2))
    · refine sum_le_sum fun i _ => ?_
      unfold g
      nlinarith [sq_nonneg (‖b i‖ - ‖c i‖)]
    rw [← Finset.mul_sum,sum_add_distrib,sb,sc]
    linarith
  apply lt_of_le_of_lt (b := ∑ i ∈ T, f i * g i)
  · refine sum_le_sum fun i _ => ?_
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (show 0 ≤ ‖b i‖ + ‖c i‖ by positivity)]
    simpa [f,g,mul_comm] using mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le (b i) (c i))
      (show 0 ≤ ‖b i‖ + ‖c i‖ by positivity)
  have vp : 0 < V := by linarith
  apply (sq_lt_sq₀ (sum_nonneg fun i _ => by unfold f g; positivity) (by positivity)).mp
  apply lt_of_le_of_lt (sum_mul_sq_le_sq_mul_sq T f g)
  apply lt_of_le_of_lt (mul_le_mul move small (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))
  nlinarith [mul_le_mul_of_nonneg_right v vp.le]

/-- One event has excess at most one half the sum of absolute differences,
because total masses agree. -/
theorem excess {β : Type} (T : Finset β) (x y : β → ℝ) (A : β → Prop)
    (total : ∑ i ∈ T, x i = ∑ i ∈ T, y i) :
    2 * ((∑ i ∈ T, if A i then x i else 0) - ∑ i ∈ T, if A i then y i else 0) ≤
      ∑ i ∈ T, |x i - y i| := by
  have h : ∑ i ∈ T, ((if A i then x i else 0) - (if A i then y i else 0)) * 2 ≤
      ∑ i ∈ T, (|x i - y i| + (x i - y i)) := by
    refine sum_le_sum fun i _ => ?_
    by_cases a : A i
    · simp only [a,ite_true]; linarith [le_abs_self (x i - y i)]
    · simp only [a,ite_false]; linarith [neg_le_abs (x i - y i)]
  rw [← sum_mul,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,total] at h
  linarith

namespace Law

/-- An explicit expansion of a finite law and its translate in squares
of coefficients. The inputs include the Parseval identities. -/
structure Expansion {α : Type} [Fintype α] (p : Law α) (D : α → Sample) (g : W) where
  T : Finset Sample
  b : Sample → ℂ
  c : Sample → ℂ
  V : ℝ
  variance : 0.99 ≤ V
  mass_b : ∑ i ∈ T, ‖b i‖^2 = V
  mass_c : ∑ i ∈ T, ‖c i‖^2 = V
  distance : ∑ i ∈ T, ‖b i - c i‖^2 ≤ 7/128
  law_b : ∀ A : Sample → Prop, V * p.prob (fun i => A (D i)) =
    ∑ i ∈ T, if A i then ‖b i‖^2 else 0
  law_c : ∀ A : Sample → Prop, V * p.prob (fun i => A (push g (D i))) =
    ∑ i ∈ T, if A i then ‖c i‖^2 else 0

theorem spectral_of_expansion {α : Type} [Fintype α] {p : Law α} {D : α → Sample} {n : ℕ}
    (h : ∀ j : ℕ, j < n → ∀ r : ℕ, r < n → Nonempty (Expansion p D (lampMove j r))) :
    p.spectral n D := by
  intro j hj r hr A
  obtain ⟨e⟩ := h j hj r hr
  have a := excess e.T (fun i => ‖e.b i‖^2) (fun i => ‖e.c i‖^2) A
    (e.mass_b.trans e.mass_c.symm)
  rw [← e.law_b,← e.law_c] at a
  have b := variation e.T e.b e.c e.variance e.mass_b e.mass_c e.distance
  apply le_of_mul_le_mul_left _ (show 0 < e.V by linarith [e.variance])
  linarith

end Law
end LampQueries
