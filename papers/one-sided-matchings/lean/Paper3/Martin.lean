import Paper2.Martin
import Paper3.BorelDeterminacy

/-!
# Paper 3, Appendix A.3: Martin's Borel determinacy theorem

Proves `Paper3.GaleStewart.BorelDeterminacy` ([Mar75, p. 371]) from Paper 2's
alternating-history formulation `Paper2.EdgeGame.borelDeterminacy`, which adapts
Sven Manthe's proof of Borel determinacy.
-/

namespace Paper3.GaleStewart

/-- **Martin's Borel determinacy theorem [Mar75] (Appendix A.3)**: derived from Paper 2's
alternating-history determinacy theorem by reconstructing each player's earlier moves
from the opponent's prefix. -/
theorem martin : BorelDeterminacy := by
  intro A hA
  have h : MeasurableSet A := by rwa [← BorelSpace.measurable_eq] at hA
  rcases Paper2.EdgeGame.borelDeterminacy A h with ⟨σ, hσ⟩ | ⟨τ, hτ⟩
  · exact Or.inl ⟨Paper2.EdgeGame.firstOfHistory σ,
      fun b => hσ _ (Paper2.EdgeGame.follows_first σ b)⟩
  · exact Or.inr ⟨Paper2.EdgeGame.secondOfHistory τ,
      fun a => hτ _ (Paper2.EdgeGame.follows_second τ a)⟩

end Paper3.GaleStewart
