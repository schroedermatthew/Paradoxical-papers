import Paper6.LiftActualBridge
import Paper6.MarkActualPartialII

/-! # The marking recursion and two distinct completions (§§6.3, 7.1, 7.5)

Every admissible marking supplies both partial copies. The incident
bounds make the layerwise update available for every such input,
whether the marks are from the finite recursion or the limit. -/

noncomputable section
namespace Paper6.Lift
open Classical Finset Paper5.Exterior Paper5.Reduction Paper6.Flow Paper6.Board

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  [ContinuousConstSMul Γ B] {m n ℓ h : ℕ}
  (A : Graph Γ B n ℓ) (d : Basis Γ m) (q : ℕ)
  (D : Proper (d.S ∪ A.T.image Inv.inv)) (big : 6 < n-ℓ) (room : (ℓ:ℝ)+2 ≤ (h:ℝ))

/-- (18), including the alternative bit at any unprotected root. -/
theorem fillerII (large : q+1+h+ℓ+2 ≤ n-ℓ-h) :
    Filler (setupII A d q D big room) := by
  intro Z _ _ _ _ _ J E w t _ u k
  refine solutions_of_copies A d q D u k large (preII A d q D u k)
    (preII_count A d q D u k) (fun _ => rfl) (fun _ => rfl) ?_ (preII_borel A d q D u k)
  rintro ⟨b,i,j|v⟩ z <;> rfl

end Paper6.Lift
