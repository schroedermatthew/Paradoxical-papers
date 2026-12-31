import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homeomorph.Lemmas

/-! # §7.6. Passing a finite clopen decomposition to a dense family

Images of pieces, including repeated labels, can be retained exactly.
So every partition and disjointness test on the output table is unchanged.
-/

open Set Filter Topology
namespace Paper7.Capped

variable {X H : Type} [TopologicalSpace X] [CompactSpace X]

theorem clopen_image (act : H → X ≃ₜ X) {g : X ≃ₜ X}
    (hg : g.toContinuousMap ∈ closure (range fun h => (act h).toContinuousMap))
    {U : Set X} (hu : IsClopen U) : ∃ h, act h '' U = g '' U := by
  have hv : IsClopen (g '' U) :=
    ⟨g.isClosedMap U hu.1,g.isOpenMap U hu.2⟩
  have good : ∀ᶠ f : C(X,X) in 𝓝 g.toContinuousMap,
      MapsTo f U (g '' U) ∧ MapsTo f Uᶜ (g '' U)ᶜ := by
    apply Filter.Eventually.and
    · exact ContinuousMap.eventually_mapsTo hu.1.isCompact hv.2 (fun x hx => ⟨x,hx,rfl⟩)
    · apply ContinuousMap.eventually_mapsTo hu.compl.1.isCompact hv.compl.2
      rintro x hx ⟨y,hy,eq⟩
      exact hx (g.injective eq ▸ hy)
  obtain ⟨_,⟨a,b⟩,h,rfl⟩ := mem_closure_iff_nhds.mp hg _ good
  refine ⟨h,Subset.antisymm a.image_subset ?_⟩
  intro z hz
  obtain ⟨x,rfl⟩ := (act h).surjective z
  exact ⟨x,Classical.byContradiction fun hx => b hx hz,rfl⟩

theorem same_tables (act : H → X ≃ₜ X) {ι : Type}
    (U : ι → Set X) (hu : ∀ i, IsClopen (U i)) (g : ι → X ≃ₜ X)
    (hg : ∀ i, (g i).toContinuousMap ∈ closure (range fun h => (act h).toContinuousMap)) :
    ∃ h : ι → H, (fun i => act (h i) '' U i) = fun i => g i '' U i := by
  choose h hh using fun i => clopen_image act (hg i) (hu i)
  exact ⟨h,funext hh⟩

end Paper7.Capped
