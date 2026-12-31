import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! §9.1. Failure of the left Følner criterion yields expansion by every
prescribed integer factor, including on the empty set. -/

open Finset
open scoped Classical Pointwise
namespace Paper8

def LeftFolner (Q : Type) [Group Q] : Prop :=
  ∀ T : Finset Q, 1 ∈ T → ∀ ε : ℝ, 0 < ε →
    ∃ E : Finset Q, E.Nonempty ∧ ((T*E).card : ℝ) < (1+ε) * E.card

def Expansion (Q : Type) [Group Q] : Prop :=
  ∀ M : ℕ, ∃ A : Finset Q, ∀ E : Finset Q, M * E.card ≤ (A*E).card

theorem expansion_of_not_leftFolner (Q : Type) [Group Q] (hna : ¬ LeftFolner Q) :
    Expansion Q := by
  unfold LeftFolner at hna
  push Not at hna
  obtain ⟨T,_,ε,hε,hT⟩ := hna
  have grow (E : Finset Q) : (1+ε) * E.card ≤ ((T*E).card : ℝ) := by
    by_cases h : E.Nonempty
    · exact hT E h
    · simp [not_nonempty_iff_eq_empty.mp h]
  have iter (E : Finset Q) (n : ℕ) :
      (1+ε)^n * E.card ≤ ((T^n * E).card : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (grow _)
  intro M
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (M : ℝ) (show 1 < 1+ε by linarith)
  refine ⟨T^n, fun E => ?_⟩
  have hb := (mul_le_mul_of_nonneg_right hn.le (Nat.cast_nonneg (α := ℝ) E.card)).trans (iter E n)
  exact_mod_cast hb

end Paper8
