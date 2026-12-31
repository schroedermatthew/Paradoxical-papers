import Paper7.RecurrentDispatch
import Paper7.RecurrentGame
import Paper7.RecurrentPatch
import Paper7.RecurrentSingles
import Paper7.TestActions

/-! # Paper 7, Theorem A. Exact thresholds for all three actions -/

open Function TopologicalSpace
namespace Paper7
namespace Recurrent

theorem free_lower {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (pos : 1 ≤ k) (hk : k < n) :
    ¬ Packs Γ (Y n) (k+1) k := by
  intro h
  obtain ⟨P⟩ := free_scores h
  obtain ⟨G⟩ := Game.values hn P
  exact G.contradiction_of_patch hn hk pos (G.patch_costs hn hk pos)

/-- The compact free minimal Cantor extension, including its factor map and threshold. -/
def ExactCantor (n : ℕ) : Prop :=
  ∃ A : Paper7.Extension.Data Γ (Y n) (Z n), A.j = Subtype.val ∧
    letI : MeasurableSpace A.K := borel _
    Nonempty A.K ∧ CompactSpace A.K ∧ MetrizableSpace A.K ∧ ZeroDimensionalSpace A.K ∧
    PerfectSpace A.K ∧ ContinuousConstSMul Γ A.K ∧ MulAction.IsMinimal Γ A.K ∧
    (∀ g : Γ, g ≠ 1 → ∀ x : A.K, g • x ≠ x) ∧ Surjective A.proj ∧
    ClopenEquiv Γ A.K (n+1) n ∧ ∀ k, 1 ≤ k → k < n → ¬ Packs Γ A.K (k+1) k

theorem free_minimal (n : ℕ) (hn : 2 ≤ n) : ExactCantor n :=
  conditional_extension hn (free_lower hn)

end Recurrent

theorem theoremA (n : ℕ) (hn : 2 ≤ n) :
    Recurrent.ExactCantor n ∧ TreeGame.Exact n (TreeGame.X n) ∧
    TreeGame.Exact n (Arrays.Example.T n) :=
  ⟨Recurrent.free_minimal n hn, TreeGame.theoremA_test_actions n hn⟩

end Paper7
