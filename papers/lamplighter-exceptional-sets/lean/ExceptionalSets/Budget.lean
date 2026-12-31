import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! §4.1. The number of prefix maps used at successive levels. -/
noncomputable section
namespace ExceptionalSets

def stage (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => stage c i + 2^i * (c*2^i)

def budget (p c i : ℕ) := 2 * p^(7*(c*2^i))

theorem step_budget {p a J R m : ℕ} (hp : 2 ≤ p) (ha : 1 ≤ a)
    (hj : J ≤ a) (hm : m ≤ p^a) :
    let u := 4^J*(m*R)
    u ≤ p^(7*a)*R ∧ R + J*(p^a*(p^a*u)) ≤ p^(7*a)*R := by
  have ja : J ≤ p^a := hj.trans ((Nat.lt_two_pow_self).le.trans
    (Nat.pow_le_pow_left hp _))
  have four : 4^J ≤ p^(2*a) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (by nlinarith : 4 ≤ p^2) J).trans
      (Nat.pow_le_pow_right (by positivity) hj)
  have up : 4^J*(m*R) ≤ p^(3*a)*R := by
    calc
      _ ≤ p^(2*a)*(p^a*R) := Nat.mul_le_mul four (Nat.mul_le_mul_right _ hm)
      _ = _ := by rw [← mul_assoc,← pow_add,show 2*a+a=3*a by omega]
  refine ⟨up.trans (Nat.mul_le_mul_right R (Nat.pow_le_pow_right (by omega) (by omega))),?_⟩
  have le : J*(p^a*(p^a*(4^J*(m*R)))) ≤ p^(6*a)*R := by
    calc
      _ ≤ p^a*(p^a*(p^a*(p^(3*a)*R))) := by gcongr
      _ = _ := by simp only [← mul_assoc,← pow_add]; rw [show a+(a+(a+3*a))=6*a by omega]
  have h : R ≤ p^(6*a)*R := Nat.le_mul_of_pos_left R (by positivity)
  calc
    _ ≤ 2*(p^(6*a)*R) := by omega
    _ ≤ p*(p^(6*a)*R) := Nat.mul_le_mul_right _ hp
    _ = p^(6*a+1)*R := by rw [pow_succ',mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right R (Nat.pow_le_pow_right (by omega) (by omega))

theorem budget_succ (p c i : ℕ) :
    budget p c (i+1) = p^(7*(c*2^i))*budget p c i := by
  unfold budget
  rw [pow_succ,show 7*(c*(2^i*2)) = 7*(c*2^i)+7*(c*2^i) by ring,pow_add]
  ring

end ExceptionalSets
