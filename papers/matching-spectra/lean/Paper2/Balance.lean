import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring.RingNF

/-! §6.2, Steps 1 and 3. The excess of the total mass at even levels
over the total at odd levels for the fixed list with varying pivot. -/

namespace Paper2.Balance

variable {m : ℕ}

def mass (h m : ℕ) : ℕ → ℕ
  | 0 => h ^ (2*m)
  | a+1 => (h+1) * h ^ (2*m-(a+1))

def evenMass (h m n : ℕ) := ∑ j ∈ Finset.range (n+1), mass h m (2*j)
def oddMass (h m n : ℕ) := ∑ j ∈ Finset.range n, mass h m (2*j+1)

/-- At every even cut the excess mass is exactly the residual power. -/
theorem excess (h : ℕ) {n : ℕ} (hn : n ≤ m) :
    evenMass h m n = oddMass h m n + h ^ (2*m-2*n) := by
  induction n with
  | zero => simp [evenMass, oddMass, mass]
  | succ n ih =>
    unfold evenMass oddMass at *
    rw [Finset.sum_range_succ, Finset.sum_range_succ (n := n) (f := fun j =>
      mass h m (2*j+1)), ih (by omega)]
    have e : 2*(n+1) = 2*n+1+1 := by omega
    have e₁ : 2*m-2*n = 2*m-(2*n+1)+1 := by omega
    have e₂ : 2*m-(2*n+1) = 2*m-(2*n+1+1)+1 := by omega
    simp only [e, mass, e₁, e₂, pow_succ]
    ring

theorem total_excess (h m : ℕ) : evenMass h m m = oddMass h m m + 1 := by
  simpa using excess h (le_refl m)

end Paper2.Balance
