import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Paper7.ThresholdMedian

/-!
# Paper 7, §§3.2–3.5. Integer obstruction on the tree

The input to the exclusion is the joint bound for each prescribed star.
It includes the geometric gluing of the strategies on the remote halves.
-/

namespace Paper7.Threshold

/-- Equations (3) and (6). At height R all k + 1 starts are retained. -/
def cutoff (k R : ℕ) (t : ℤ) : ℤ := if t < (R : ℤ) then k else -1

theorem cutoff_le (k R : ℕ) (t : ℤ) : cutoff k R t ≤ k := by
  unfold cutoff
  split <;> omega

/-- §3.5. Integrality prevents the first rise from zero, and the final
stationary step forces a positive value. -/
theorem integer_obstruction {n k R : ℕ} (hk : k < n) (b : ℤ → ℤ)
    (low : ∀ t < -(R : ℤ), b t = 0)
    (high : b ((R : ℤ) + 1) = b R)
    (step : ∀ t, (n : ℤ) * b t ≤ (n + 1 : ℤ) * b (t - 1) + cutoff k R t) : False := by
  have nonpos : ∀ t, b t ≤ 0 := by
    apply by_height (-(R : ℤ)) (fun t ht => (low t ht).le)
    intro t _ ih
    have h := mul_nonpos_of_nonneg_of_nonpos
      (show (0 : ℤ) ≤ n + 1 by omega) (ih (t-1) (by omega))
    have hlt : (n : ℤ) * b t < n := by
      have hkn : (k : ℤ) < n := by omega
      linarith only [step t, h, cutoff_le k R t, hkn]
    by_contra! hpos
    have := mul_le_mul_of_nonneg_left (show 1 ≤ b t by omega) (Int.natCast_nonneg n)
    simpa using this.trans_lt hlt
  have last := step (R+1)
  rw [high, add_sub_cancel_right, cutoff, ite_eq_right (by omega)] at last
  linarith [nonpos R]

/-- §§3.4–3.5. The same sequence of medians works at every height. -/
theorem tree_obstruction {n k R : ℕ} (hk : k < n) (b : ℤ → Palette n → ℤ)
    (low : ∀ t < -(R : ℤ), ∀ c, b t c = 0)
    (high : ∀ c, b ((R : ℤ)+1) c = b R c)
    (joint : ∀ t : ℤ, ∀ I O : Finset (Palette n),
      I.card = n → O.card = n+1 → Disjoint I O →
      (∑ c ∈ I, b t c) - (∑ c ∈ O, b (t-1) c) ≤ cutoff k R t) : False := by
  apply integer_obstruction (R := R) hk (fun t => median (b t))
  · intro t ht
    rw [funext (low t ht), median_const]
  · rw [funext high]
  · intro t
    obtain ⟨I,O,hI,hO,hd,_,_,hl,hu⟩ := median_totals (b t) (b (t-1)) (b (t-1))
      (fun _ => le_rfl) ∅ (a := n) (b := n+1) (by simp; omega)
    push_cast at hu
    linarith only [joint t I O hI hO hd, hl, hu]

/-- §3.5. At equality k = n, one forward path per edge passes every test with R = 1. -/
theorem boundary_step (n : ℕ) (t : ℤ) :
    let b := fun s : ℤ => if s < 0 then (0 : ℤ) else 1
    (n : ℤ) * b t ≤ (n + 1 : ℤ) * b (t-1) + cutoff n 1 t := by
  dsimp [cutoff]
  split_ifs <;> simp <;> omega

end Paper7.Threshold
