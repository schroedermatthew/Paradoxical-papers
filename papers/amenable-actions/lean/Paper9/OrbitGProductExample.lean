import Paper9.OrbitGProductSystems
import Paper9.AFFlipExample
import Paper9.BitExampleGroup
import Paper8.FolnerObstruction

/-! §9.5. The specific product from the example at the end of §4. -/

open MeasureTheory
namespace Paper9.OrbitG.Product
open Embed

theorem example95 {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] [Nonempty Y] [TotallyDisconnectedSpace Y]
    [MulAction Z Y] [ContinuousConstSMul Z Y] (hm : MulAction.IsMinimal Z Y)
    (ν : Measure Y) [IsProbabilityMeasure ν] [SMulInvariantMeasure Z Y ν] :
    ∃ (L X : Type) (_ : Group L) (_ : Countable L)
      (_ : MetricSpace X) (_ : CompactSpace X) (_ : Nonempty X)
      (_ : PerfectSpace X) (_ : TotallyDisconnectedSpace X)
      (_ : MeasurableSpace X) (_ : BorelSpace X) (_ : MulAction L X)
      (_ : ContinuousConstSMul L X),
      LocallyFiniteGroup L ∧ LocallyFiniteGroup ((Z × L) ⧸ Subgroup.center (Z × L)) ∧
      PerfectSpace (Y × X) ∧ MulAction.IsMinimal (Z × L) (Y × X) ∧
      ¬ Tower.Boundary (Z × L) (Y × X) ∧
      SingleHomeomorphism (Orbit (Z × L) (X := Y × X)) := by
  obtain ⟨L,X,l,c,m,k,n,p,d,s,b,a,t,lf,hn,h,_⟩ := AFFlip.example4
  exact ⟨L,X,l,c,m,k,n,p,d,s,b,a,t,lf,extension hm ν lf hn h⟩

theorem cyclic_invariant (Y : Type) [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] [Nonempty Y] [MulAction Z Y] [ContinuousConstSMul Z Y] :
    ∃ ν : Measure Y, IsProbabilityMeasure ν ∧ SMulInvariantMeasure Z Y ν := by
  by_contra h
  exact Paper8.not_leftFolner_of_noInvariant (G := Z) (X := Y) h (Amenable.comm Z)

theorem example95' {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] [Nonempty Y] [TotallyDisconnectedSpace Y]
    [MulAction Z Y] [ContinuousConstSMul Z Y] (hm : MulAction.IsMinimal Z Y)
    :
    ∃ (L X : Type) (_ : Group L) (_ : Countable L)
      (_ : MetricSpace X) (_ : CompactSpace X) (_ : Nonempty X)
      (_ : PerfectSpace X) (_ : TotallyDisconnectedSpace X)
      (_ : MeasurableSpace X) (_ : BorelSpace X) (_ : MulAction L X)
      (_ : ContinuousConstSMul L X),
      LocallyFiniteGroup L ∧ LocallyFiniteGroup ((Z × L) ⧸ Subgroup.center (Z × L)) ∧
      PerfectSpace (Y × X) ∧ MulAction.IsMinimal (Z × L) (Y × X) ∧
      ¬ Tower.Boundary (Z × L) (Y × X) ∧
      SingleHomeomorphism (Orbit (Z × L) (X := Y × X)) := by
  obtain ⟨ν,hν,i⟩ := cyclic_invariant Y
  exact example95 hm ν

end Paper9.OrbitG.Product

namespace Paper9.Bits
open Embed OrbitG
variable {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [CompactSpace Y] [Nonempty Y] [PerfectSpace Y] [TotallyDisconnectedSpace Y]

local instance : Countable Z := Countable.of_equiv ℤ Multiplicative.ofAdd
local instance : Infinite Z := Infinite.of_injective Multiplicative.ofAdd Multiplicative.ofAdd.injective

theorem example34' [MulAction Z Y] [ContinuousConstSMul Z Y]
    (hm : MulAction.IsMinimal Z Y) :
    ∃ ν : Measure Y, IsProbabilityMeasure ν ∧ SMulInvariantMeasure Z Y ν ∧
    ∃ (D : Set Y) (o : IsOpen D), Dense D ∧ ν Dᶜ ≠ 0 ∧
      let U := domains Z D
      let := metric (domains_open (G := Z) o)
      let := borel (Space U)
      let Γ := Gamma (domains_eq (G := Z) D)
      Nonempty (W Z ≃* Γ) ∧ MulAction.IsMinimal Γ (Space U) ∧
      SingleHomeomorphism (Orbit Γ (X := Space U)) ∧
      ¬ Tower.Boundary Γ (Space U) ∧ ¬ ConditionN Γ (Space U) := by
  obtain ⟨ν,hν,i⟩ := OrbitG.Product.cyclic_invariant Y
  exact ⟨ν,hν,i,example34 hm ν⟩

end Paper9.Bits
