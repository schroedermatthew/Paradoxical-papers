import FiniteSeries.Kernel

/-! # §3.2. From a polynomial estimate to a doubling scale -/

noncomputable section
namespace FiniteSeries
open Set Filter
open scoped Classical

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Balls
variable {Q : Type} [Group Q] (D : Balls G) (π : G →* Q)

def qball (n : ℕ) := (D.B n).image π

theorem qpos (n : ℕ) : 0 < (D.qball π n).card :=
  Finset.card_pos.mpr ⟨_,Finset.mem_image_of_mem π (D.one n)⟩

/-- Polynomial growth from the first positive radius onward. -/
def Polynomial (b : ℕ) := ∃ c : ℕ, ∀ n : ℕ, 0 < n → (D.qball π n).card ≤ c * n^b

theorem five (n : ℕ) : n < 5^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ];omega

/-- The integer j is k/2 in equation (5). -/
theorem doubling {b : ℕ} (h : D.Polynomial π b) (r : ℕ) :
    ∃ j : ℕ, r ≤ 2*j ∧ (D.qball π (5*j)).card ≤ 5^(b+1)*(D.qball π j).card := by
  obtain ⟨c,hc⟩ := h
  by_contra! bad
  let a := r+1
  have p : 0 < a := Nat.succ_pos _
  have lo (n : ℕ) : (5^(b+1))^n ≤ (D.qball π (5^n*a)).card := by
    induction n with
    | zero => rw [pow_zero];exact D.qpos π _
    | succ n ih =>
      rw [pow_succ' (5^(b+1)) n,pow_succ' 5 n,mul_assoc 5]
      have ge : a ≤ 5^n * a := Nat.le_mul_of_pos_left _ (pow_pos (by decide) n)
      exact (Nat.mul_le_mul_left _ ih).trans (bad _ (by unfold a at *;omega)).le
  have upper (n : ℕ) : 5^n ≤ c*a^b := by
    have z := (lo n).trans (hc _ (Nat.mul_pos (pow_pos (by decide) _) p))
    rw [pow_succ, mul_pow, ← pow_mul, Nat.mul_comm b n, pow_mul, mul_comm ((5^n)^b),
      mul_pow, mul_comm ((5^n)^b), ← mul_assoc] at z
    exact Nat.le_of_mul_le_mul_right z (pow_pos (pow_pos (by decide) _) _)
  exact (five _).not_ge (upper _)
end Balls
end FiniteSeries
