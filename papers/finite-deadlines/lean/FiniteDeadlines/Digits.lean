import FiniteDeadlines.Periods

/-! # §5. Compatible centered residues with two eventual digits -/
noncomputable section
open Finset Filter
open scoped Classical
namespace FiniteDeadlines.Clockwork

namespace Plan

variable (B : Plan)

def cut (q a : ℤ) := (a+q) % (2*q) - q

theorem cut_bound {q : ℤ} (p : 0 < q) (a : ℤ) : -q ≤ cut q a ∧ cut q a < q := by
  have := Int.emod_nonneg (a+q) (show 2*q ≠ 0 by omega)
  have := Int.emod_lt_of_pos (a+q) (show 0 < 2*q by omega)
  unfold cut
  omega

theorem cut_fixed {q a : ℤ} (h : -q ≤ a ∧ a < q) : cut q a = a := by
  rw [cut,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem cut_dvd (q a : ℤ) : 2*q ∣ cut q a - a := by
  refine ⟨-((a+q)/(2*q)),?_⟩
  rw [mul_neg]
  unfold cut
  have := Int.emod_add_mul_ediv (a+q) (2*q)
  omega

theorem cut_same {q a b : ℤ} (h : 2*q ∣ b-a) : cut q a = cut q b := by
  have t : a+q ≡ b+q [ZMOD 2*q] := Int.modEq_iff_dvd.mpr (by simpa using h)
  exact congrArg (fun n => n-q) (show (a+q)%(2*q) = (b+q)%(2*q) from t)

def bit (i : ℕ) (b : Bool) : ℤ := if b then 2*B.q i else 0

def good (x : ℕ → ℤ) (i : ℕ) := ∃ b, x (i+1) = x i + B.bit i b

def InBox (x : ℕ → ℤ) := ∀ i, -B.q i ≤ x i ∧ x i < B.q i

def coherent (x : ℕ → ℤ) := ∀ i, 2*B.q i ∣ x (i+1) - x i

def Tail (x : ℕ → ℤ) (m : ℕ) := ∀ i, m ≤ i → B.good x i

def space := {x | B.InBox x ∧ B.coherent x ∧ ∃ m, B.Tail x m}

abbrev X := ↥B.space

theorem jump {i : ℕ} (b : Bool) : 0 ≤ B.bit i b ∧ B.bit i b ≤ 2*B.q i := by
  have := B.positive i
  cases b <;> simp [bit] <;> omega

theorem margin (x : B.X) (i : ℕ) (h : B.good x.val i) :
    2*(x.val (i+1)) < B.q (i+1) ∧ -B.q (i+1) < 2*(x.val (i+1)) := by
  obtain ⟨b,e⟩ := h
  have := B.jump (i := i) b
  have := B.growth i
  have := B.positive i
  have := x.property.1 i
  omega

theorem m_tail (m : ℕ) : Measurable fun x => B.Tail x m := by
  apply Measurable.forall
  intro i
  by_cases e : m ≤ i
  · simp only [e,true_implies]
    apply Measurable.exists
    intro b
    exact (measurable_pi_apply _).eq (by fun_prop)
  simp [e]

theorem m_space : MeasurableSet B.space := by
  unfold space
  rw [measurableSet_setOfPred]
  refine Measurable.and ?_ (Measurable.and ?_ (Measurable.exists B.m_tail))
  · exact Measurable.forall fun i => Measurable.and
      (measurable_const.le' (measurable_pi_apply i)) ((measurable_of_countable (fun a : ℤ => a < B.q i)).comp (measurable_pi_apply i))
  apply Measurable.forall
  intro i
  exact (measurable_of_countable (fun a : ℤ => 2*B.q i ∣ a)).comp
    ((measurable_pi_apply (i+1)).sub (measurable_pi_apply i))

instance : StandardBorelSpace B.X := B.m_space.standardBorel

end Plan
end FiniteDeadlines.Clockwork
