import Paper7.AutoFinite
import Paper7.TreeSharp

/-! # Theorem B. Pairing and permutations, including sharpness on the rooted trees -/

open Function Set Paper7.Pairing Paper7.Threshold
open Paper7.Arrays.Example (Γ)
namespace Paper7

def Pairings (G X : Type) [Group G] [MulAction G X] [TopologicalSpace X]
    [MeasurableSpace X] (S : Finset G) : Prop :=
  (∃ w : X → Word S, SquareMatching S w) ∧
  (∃ F : X ≃ᵐ X, Auto.FourStep (fun i : S => i.val) F) ∧
  Auto.FiniteOrders (orbitGraph (X := X) (fun i : S => i.val))

open TreeGame in
theorem theoremB :
    (∀ (G X : Type) [Group G] [MulAction G X] [TopologicalSpace X]
      [MeasurableSpace X] [BorelSpace X] [ContinuousConstSMul G X]
      [CompactSpace X] [T2Space X] [Nonempty X], ¬ Flow.HasProbability G X →
      (∀ S : Finset G, (∀ g ∈ S, g⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
        Pairings G X S) ∧
      ∃ S : Finset G, (∀ g ∈ S, g⁻¹ ∈ S) ∧ Pairings G X S) ∧
    ∀ n : ℕ, 2 ≤ n →
      (∃ f : X n → X n, Measurable f ∧ Involutive f ∧
        ∀ x, (square (Graph n)).Adj x (f x)) ∧
      (¬ ∃ f : X n → X n, Measurable f ∧ Involutive f ∧
        ∀ x, (Graph n).Adj x (f x)) ∧
      (¬ ∃ w : X n → Γ n, IsLocallyConstant w ∧ Involutive (fun x => w x • x) ∧
        ∀ x, w x • x ≠ x) := by
  refine ⟨?_,theoremB_b⟩
  intro G X _ _ _ _ _ _ _ _ _ no
  exact ⟨Auto.theoremB_ac_finset no,Auto.theoremB_ac_finite_moves no⟩

end Paper7
