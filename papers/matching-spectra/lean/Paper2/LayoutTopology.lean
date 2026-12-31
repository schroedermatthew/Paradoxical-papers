import Mathlib.Topology.Separation.CompletelyRegular
import Paper2.LayoutSeed

/-! The initial graph and all its completions use this one Cantor space. -/

open TopologicalSpace
namespace Paper2.Layout
open Rooted.Rows

variable {d t m : ℕ} (hd : 2 ≤ d) (hm : 0 < m) (n : Fin (d-1) → ℕ) (g : Fin t → ℕ)

local notation "L" => layered (Sum.elim n g) hd hm
local notation "V" => Space hd hm n g
local notation "B" => Base hd hm n g
local notation "Y" => Aux d g × Graph.Stream

private theorem sum_metrizable {A C : Type} [TopologicalSpace A] [TopologicalSpace C]
    [CompactSpace A] [CompactSpace C] [MetrizableSpace A] [MetrizableSpace C] :
    MetrizableSpace (A ⊕ C) := inferInstance

private theorem sum_zero {A C : Type} [TopologicalSpace A] [TopologicalSpace C]
    [CompactSpace A] [CompactSpace C] [MetrizableSpace A] [MetrizableSpace C]
    [ZeroDimensionalSpace A] [ZeroDimensionalSpace C] :
    ZeroDimensionalSpace (A ⊕ C) := inferInstance

private theorem full_disconnected {C A : Type} [Finite C] [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] (D : Rooted.Rules C A d) :
    TotallyDisconnectedSpace D.Full := inferInstance

private theorem full_measurable {C A : Type} [Finite C] [Finite A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] (D : Rooted.Rules C A d) :
    BorelSpace D.Full := inferInstance

private theorem stream_perfect (A : Type) [TopologicalSpace A] :
    PerfectSpace (A × Graph.Stream) := by
  constructor
  rintro ⟨a, x⟩ _
  apply accPt_iff_nhds.mpr
  intro U hU
  have : PerfectSpace Graph.Stream := perfect_binary_streams
  obtain ⟨y, ⟨hy, _⟩, hne⟩ := accPt_iff_nhds.mp
    (PerfectSpace.univ_preperfect x (Set.mem_univ _)) (Prod.mk a ⁻¹' U)
    ((Continuous.prodMk_right a).continuousAt hU)
  exact ⟨(a, y), ⟨hy, Set.mem_univ _⟩, fun he => hne (congrArg Prod.snd he)⟩

theorem space_metrizable : MetrizableSpace V := by
  have : MetrizableSpace (B ⊕ Y) := sum_metrizable
  exact sum_metrizable

theorem space_zero : ZeroDimensionalSpace V := by
  have : TotallyDisconnectedSpace (L).rules.Full := full_disconnected _
  have : ZeroDimensionalSpace B := inferInstance
  have : MetrizableSpace (B ⊕ Y) := sum_metrizable
  have : ZeroDimensionalSpace (B ⊕ Y) := sum_zero
  exact sum_zero

theorem space_perfect : PerfectSpace V := by
  have : PerfectSpace B := stream_perfect _
  have : PerfectSpace Y := aux_perfect
  have : PerfectSpace (B ⊕ Y) := Graph.sum_perfectSpace
  exact Graph.sum_perfectSpace

theorem space_borel : BorelSpace V := by
  have : BorelSpace (L).rules.Full := full_measurable _
  have : BorelSpace B := inferInstance
  have : BorelSpace (B ⊕ Y) := Graph.sum_borelSpace
  exact Graph.sum_borelSpace

end Paper2.Layout
