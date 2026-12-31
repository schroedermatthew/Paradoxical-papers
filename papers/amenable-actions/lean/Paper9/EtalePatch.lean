import Paper9.EtaleAtlas
import Mathlib.Topology.InductiveDimension.Classes

/-! §3.2. An arrow belongs to a compact open set on which
source and target are injective, with clopen images. -/

open Set Topology Filter TopologicalSpace
noncomputable section
namespace Paper9.Cut

namespace Etale
variable {X D : Type} [TopologicalSpace X] [TopologicalSpace D] (E : Etale X D)

structure Patch where
  K : Set D
  src_chart : OpenPartialHomeomorph D X
  dst_chart : OpenPartialHomeomorph D X
  src_eq : E.src = src_chart
  dst_eq : E.dst = dst_chart
  src_le : K ⊆ src_chart.source
  dst_le : K ⊆ dst_chart.source
  left : IsClopen (E.src '' K)
  right : IsClopen (E.dst '' K)

theorem patch [T2Space X] [CompactSpace X] [ZeroDimensionalSpace X] (d : D) :
    ∃ p : E.Patch, d ∈ p.K := by
  obtain ⟨s,m,e⟩ := E.src_local d
  obtain ⟨t,n,a⟩ := E.dst_local d
  let V := s.source ∩ t.source
  have o : IsOpen (s '' V) := (s.isOpen_image_iff_of_subset_source inter_subset_left).mpr
    (s.open_source.inter t.open_source)
  obtain ⟨U,cl,u,b⟩ := isTopologicalBasis_isClopen.exists_subset_of_mem_open
    (show s d ∈ s '' V from mem_image_of_mem _ ⟨m,n⟩) o
  have c : IsClopen U := cl
  have f : U ⊆ s.target := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := b hx
    exact s.map_source hz.1
  let K := s.symm '' U
  have sub : K ⊆ V := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,rfl⟩ := b hx
    rwa [s.left_inv hz.1]
  have i : IsOpen K := (s.symm.isOpen_image_iff_of_subset_source f).mpr c.2
  have j : IsCompact K := c.1.isCompact.image_of_continuousOn (s.symm.continuousOn.mono f)
  have l : K ⊆ s.source := fun _ h => (sub h).1
  have r : K ⊆ t.source := fun _ h => (sub h).2
  refine ⟨⟨K,s,t,e,a,l,r,?_,?_⟩,⟨s d,u,s.left_inv m⟩⟩
  · rw [e]
    exact ⟨(j.image_of_continuousOn (s.continuousOn.mono l)).isClosed,
      (s.isOpen_image_iff_of_subset_source l).mpr i⟩
  · rw [a]
    exact ⟨(j.image_of_continuousOn (t.continuousOn.mono r)).isClosed,
      (t.isOpen_image_iff_of_subset_source r).mpr i⟩

namespace Patch
variable {E} (p : E.Patch)

theorem src_back {g : D} (m : g ∈ p.K) : p.src_chart.symm (E.src g) = g := by
  rw [p.src_eq,p.src_chart.left_inv (p.src_le m)]

theorem dst_back {g : D} (m : g ∈ p.K) : p.dst_chart.symm (E.dst g) = g := by
  rw [p.dst_eq,p.dst_chart.left_inv (p.dst_le m)]

end Patch
end Etale
end Paper9.Cut
