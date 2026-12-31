import Paper7.RecurrentSinglesRaw
import Paper7.RecurrentInequality

/-! # Paper 7, §7. The four singleton tests for signed game values -/

noncomputable section
open Function Set Classical
namespace Paper7.Recurrent.Game.Values
variable {n k : ℕ} {P : FreeScores n k} (G : Values P)

theorem raw_singles (hn : 2 ≤ n) (t : ℤ) (ht : -((P.R+1 : ℕ) : ℤ) ≤ t) :
    (G.levels hn).RawSingles k (P.R+1) t :=
  G.raw_singles_of_cost hn (fun h => G.single_cost h) t ht

/-- The remaining input to the threshold contradiction is exactly the
inductive estimate on the target patches. -/
theorem contradiction_of_patch (hn : 2 ≤ n) (hk : k < n) (pos : 0 < k)
    (patch : ∀ t, -((P.R+1 : ℕ) : ℤ) ≤ t →
      (∀ s < t, (G.levels hn).Good k s) → (G.levels hn).PatchCosts k t) : False :=
  signed_obstruction hn G.basePairs G.upperPairs hk pos (G.levels_low hn)
    (G.levels_high hn) patch (G.raw_singles hn)

end Paper7.Recurrent.Game.Values
