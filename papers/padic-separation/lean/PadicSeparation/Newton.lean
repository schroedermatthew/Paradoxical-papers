import PadicSeparation.Basic
import Mathlib.NumberTheory.Padics.Hensel

/-! # §3.2. The precision loss from the discriminant congruence -/

noncomputable section
open Polynomial
namespace PadicSeparation
variable {p : ℕ} [hp : Fact p.Prime]

/-- Equation (9) and the strict input bound force the exact derivative comparison. -/
theorem derivative_bound (v d Δ G : ℤ_[p]) (congr : v ∣ Δ - d^2*G)
    (small : ‖v‖ < ‖Δ‖) : ‖Δ‖ ≤ ‖d‖^2 := by
  obtain ⟨a,ha⟩ := congr
  have h : ‖Δ + -(d^2*G)‖ < ‖Δ‖ := by
    rw [← sub_eq_add_neg,ha,norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)) small
  have eq := PadicInt.norm_eq_of_norm_add_lt_left h
  rw [norm_neg,norm_mul,norm_pow] at eq
  exact eq.le.trans (mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _))

/-- The root returned by the convergent Newton construction has the distance
of the first step. The linear term dominates all higher terms. -/
theorem newton_distance (F : ℤ[X]) (x z : ℤ_[p]) (root : F.aeval z = 0)
    (close : ‖z-x‖ < ‖F.derivative.aeval x‖) :
    ‖x-z‖ * ‖F.derivative.aeval x‖ = ‖F.aeval x‖ := by
  let t := z-x
  obtain ⟨q,e⟩ := (F.map (algebraMap ℤ ℤ_[p])).binom_expansion x t
  simp only [eval_map_algebraMap, derivative_map] at e
  have zero : F.aeval (x+t) = 0 := by simpa only [t,add_sub_cancel] using root
  rw [zero] at e
  have term : (F.derivative.aeval x + q*t)*t = -F.aeval x := by
    rw [eq_neg_iff_add_eq_zero,add_comm,add_mul,mul_assoc,← sq,← add_assoc]
    exact e.symm
  have small : ‖q*t‖ < ‖F.derivative.aeval x‖ := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)) close
  have h := congrArg norm term
  rw [norm_neg,norm_mul,PadicInt.norm_add_eq_max_of_ne small.ne',max_eq_left small.le] at h
  rw [norm_sub_rev,mul_comm]
  exact h

/-- Lemma 3, (11) from (9), in squared norms. This form covers exact zeros. -/
theorem lemma3_of_congruence (F : ℤ[X]) (x Δ G : ℤ_[p])
    (h : F.aeval x ∣ Δ - (F.derivative.aeval x)^2 * G)
    (small : ‖F.aeval x‖ < ‖Δ‖) :
    ∃ z : ℤ_[p], F.aeval z = 0 ∧ ‖x-z‖^2 * ‖Δ‖ ≤ ‖F.aeval x‖^2 := by
  have bound := derivative_bound _ _ _ _ h small
  obtain ⟨z,hz,close,_⟩ := hensels_lemma (F := F) (a := x) (small.trans_le bound)
  refine ⟨z,hz,?_⟩
  rw [← newton_distance F x z hz close,mul_pow]
  exact mul_le_mul_of_nonneg_left bound (sq_nonneg _)

end PadicSeparation
