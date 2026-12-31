import Paper9.AFLocallyFinite
import Paper9.AFRealization

/-! Theorem D. TheoremD_AF has no perfectness or minimality
hypothesis. The full Cantor case combines it with Theorem 9. -/

open TopologicalSpace
namespace Paper9

theorem theoremD {G X : Type} [Group G] [Countable G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] [T2Space X] [CompactSpace X]
    [ZeroDimensionalSpace X] [SecondCountableTopology X] [PerfectSpace X] [Nonempty X]
    (hf : LocallyFiniteGroup G) (hd : ∀ x : X, Dense {y | Embed.Orbit G x y}) :
    IsAF (Embed.Orbit (X := X) G) ∧ SingleHomeomorphism (Embed.Orbit (X := X) G) := by
  have af : IsAF (Embed.Orbit (X := X) G) := theoremD_AF hf
  exact ⟨af,theorem9 af hd⟩

end Paper9
