import Paper9.CoverSum
import Paper9.CutGroupoid

/-! §3.2. Passage from the Reiter condition on compact sets of
arrows to comparison on a finite stack of units. -/
open Set Filter Topology TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.Cut.Etale
variable {X D I : Type} [TopologicalSpace X] [TopologicalSpace D] (E : Etale X D)

variable [TopologicalSpace I] [DiscreteTopology I] [Finite I] [T2Space D]
  [T2Space X] [CompactSpace X] [ZeroDimensionalSpace X]

theorem reiter (h : E.TopAmenable) (i : I) : (E.book I).Reiter := by
  intro F ε pos
  let C : Set D := ⋃ g ∈ F, range (fun x => E.label x g.1)
  have c : IsCompact C := F.finite_toSet.isCompact_biUnion
    (fun g _ => isCompact_range (E.label_continuous g.1))
  obtain ⟨w,hw⟩ := h C c ε pos
  obtain ⟨K,hK,cov⟩ := hw.supp
  obtain ⟨T,hT⟩ := E.finite_deck hK i
  have L : E.Lists w i T := fun y d ne => hT y d (cov d ne)
  refine ⟨T,(E.charts i T).weight w,(E.charts i T).continuous w hw.cont,
    ?_,E.normalized hw L,?_⟩
  · intro y s
    unfold ChartList.weight
    split
    · exact hw.nonneg _
    exact le_rfl
  intro g hg y P
  exact E.translated hw L y g (mem_iUnion₂.mpr ⟨g,hg,y.1,rfl⟩) P

theorem on_deck (h : E.TopAmenable) (i : I) : Unperforated (E.Deck I) (Units X I) :=
  theoremBb (E.reiter h i)

end Paper9.Cut.Etale
