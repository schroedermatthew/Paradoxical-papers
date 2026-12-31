import Paper9.CoverPack
import Paper9.CoverReiter

/-! Theorem B(b) in compact open bisection coordinates, on every
finite stack of units of an amenable Hausdorff étale groupoid. -/
open TopologicalSpace
namespace Paper9
open Cut

theorem theoremBb' {X D : Type} [TopologicalSpace X] [TopologicalSpace D]
    [T2Space X] [CompactSpace X] [ZeroDimensionalSpace X] [T2Space D]
    (E : Etale X D) (h : E.TopAmenable) (I : Type) [Finite I]
    [TopologicalSpace I] [DiscreteTopology I] : E.ArrowComparison I := by
  apply Etale.comparison
  cases isEmpty_or_nonempty I with
  | inr hi => exact E.on_deck h hi.some
  | inl hi =>
    intro A B _ _ n _ _
    exact ⟨⟨fun _ _ => (1,0),fun _ => IsLocallyConstant.const _,
      fun _ y => isEmptyElim y.2,fun _ _ y => isEmptyElim y.2⟩⟩

end Paper9
