import Paper7.RecurrentLevels
import Paper7.ThresholdBudget

/-! # Paper 7 §5.3. The parameters for signed threshold induction

The time argument to a pair is its actual score parameter. The shift
by the arrow height for the positive levels is performed here.
-/

noncomputable section
open Function Set Classical
namespace Paper7.Recurrent

variable {n : ℕ}

theorem budget_min (n j : ℕ) : (n:ℤ) + 3 ≤ T n j := by
  exact_mod_cast (show n + 3 ≤ T n j by rw [target_budget]; omega)

theorem width_int (n j : ℕ) (pos : 0 < j) :
    4*(n:ℤ)*2^j * T n j < ((plan n j).width:ℤ) - 2 := by
  rw [(target_formula pos).2,denominator]
  simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow]
  omega

/-- The data required to use the §7 induction at these precise levels. -/
def parameters (hn : 2 ≤ n) (b : ℤ → Threshold.Palette n → Threshold.Pair)
    (p : (j : ℕ) → ℤ → Fin (plan n (j+1)).width → Threshold.Pair) :
    Threshold.Levels n where
  d j := (plan n (j+1)).width
  E j := 4*(n:ℤ) * 2^(j+1)
  T j := T n (j+1)
  hd j := width _ _ (Nat.succ_pos j)
  hE j := by
    have : 0 < n := by omega
    positivity
  hT j := budget_min _ _
  big j := width_int _ _ (Nat.succ_pos j)
  base := b
  upper j t := p j (t - (plan n (j+1)).height)

/-- The induction costs include the exact number of signed slots and
the budget of every older level, not an independent bound. -/
theorem parameter_budget (hn : 2 ≤ n) (b p) (j : ℕ) :
    (parameters hn b p).T j = (n:ℤ) + 3 + 2*(N n (j+1):ℤ) +
      (N n (j+1):ℤ) * ∑ i ∈ Finset.range (j+1),
      ((plan n i).slots.card:ℤ) * (plan n i).budget := by
  change (T n (j+1) : ℤ) = _
  exact_mod_cast target_budget _ _

theorem signed_obstruction (hn : 2 ≤ n) (b p) {k R : ℕ} (hk : k < n) (pos : 0 < k) :
    let L := parameters hn b p
    (∀ t < -(R:ℤ), L.ZeroAt t) →
    (∀ i, L.V ((R:ℤ)+1) i = L.V R i) →
    (∀ t, -(R:ℤ) ≤ t → (∀ s < t, L.Good k s) → L.PatchCosts k t) →
    (∀ t, -(R:ℤ) ≤ t → L.RawSingles k R t) → False :=
  (parameters hn b p).signed_obstruction hk pos (fun _ => rfl)

end Paper7.Recurrent