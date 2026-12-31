import Paper9.OrbitGProduct

/-! §9.5. Every locally finite counterexample to (B) supplies a
counterexample within both group families in G(b) and G(c). -/

open Set MeasureTheory
namespace Paper9.OrbitG.Product
open Embed

abbrev Z := Multiplicative ℤ

variable {X Y L : Type} [Group L] [Countable L] [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]
  [PerfectSpace X] [TotallyDisconnectedSpace X] [TotallyDisconnectedSpace Y]
  [MulAction L X] [MulAction Z Y] [ContinuousConstSMul L X] [ContinuousConstSMul Z Y]

theorem extension (hm : MulAction.IsMinimal Z Y) (ν : Measure Y)
    [IsProbabilityMeasure ν] [SMulInvariantMeasure Z Y ν] (lf : LocallyFiniteGroup L)
    (hn : MulAction.IsMinimal L X) (h : ¬ Tower.Boundary L X) :
    LocallyFiniteGroup ((Z × L) ⧸ Subgroup.center (Z × L)) ∧
    PerfectSpace (Y × X) ∧ MulAction.IsMinimal (Z × L) (Y × X) ∧
    ¬ Tower.Boundary (Z × L) (Y × X) ∧
    SingleHomeomorphism (Orbit (Z × L) (X := Y × X)) := by
  have : PerfectSpace (Y × X) := perfect
  have v : VirtuallyPolycyclic Z := virtually_of_polycyclic (Polycyclic.abelian _)
  have m := minimal hm hn
  refine ⟨?_,inferInstance,m,fails ν h,
    theoremGb' ⊤ Subgroup.topEquiv.symm v lf m⟩
  exact central lf

end Paper9.OrbitG.Product
