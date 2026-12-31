import Paper9.EtalePatch

/-! §3.2. For compact Hausdorff unit spaces the compact open
bisection basis formulation of ampleness is equivalent to having
a clopen basis of units. Such a basis also gives local compactness. -/

open Set Topology TopologicalSpace
namespace Paper9.Cut.Etale
variable {X D : Type} [TopologicalSpace X] [TopologicalSpace D] (E : Etale X D)

/-- A basis of compact open bisections. -/
def Ample : Prop :=
  IsTopologicalBasis {K : Set D | IsOpen K ∧ IsCompact K ∧ InjOn E.src K ∧ InjOn E.dst K}

theorem ample_locallyCompact (h : E.Ample) : LocallyCompactSpace D := by
  constructor
  intro x U hx
  obtain ⟨K,⟨o,c,_⟩,m,s⟩ := h.mem_nhds_iff.mp hx
  exact ⟨K,o.mem_nhds m,s,c⟩

/-- Project compact open bisections at the unit arrows to units.
Conversely shrink a local bisection on both maps by a clopen source. -/
theorem ample_iff [CompactSpace X] [T2Space X] : E.Ample ↔ ZeroDimensionalSpace X := by
  constructor
  · intro h
    rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
    refine isTopologicalBasis_of_isOpen_of_nhds (fun _ a => a.2) (fun x U m o => ?_)
    have u : E.unit x ∈ E.src ⁻¹' U := by simpa [E.src_unit] using m
    obtain ⟨K,⟨a,b,_⟩,c,d⟩ := h.exists_subset_of_mem_open u (o.preimage E.src_continuous)
    exact ⟨E.src '' K,⟨(b.image E.src_continuous).isClosed,E.src_local.isOpenMap _ a⟩,
      ⟨E.unit x,c,E.src_unit x⟩,image_subset_iff.mpr d⟩
  intro z
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ a => a.1) fun d U m o => ?_
  obtain ⟨s,l,es⟩ := E.src_local d
  obtain ⟨t,r,et⟩ := E.dst_local d
  let V := s.source ∩ t.source ∩ U
  have openV : IsOpen V := (s.open_source.inter t.open_source).inter o
  have left : V ⊆ s.source := fun _ h => h.1.1
  obtain ⟨C,c,h,sub⟩ := exists_isClopen_mem_of_isOpen
    ((s.isOpen_image_iff_of_subset_source left).mpr openV)
    (show s d ∈ s '' V from ⟨d,⟨⟨l,r⟩,m⟩,rfl⟩)
  have tar : C ⊆ s.target := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := sub hx
    exact s.map_source (left hy)
  have back : s.symm '' C ⊆ V := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,rfl⟩ := sub hx
    rwa [s.left_inv (left hy)]
  refine ⟨s.symm '' C,⟨(s.symm.isOpen_image_iff_of_subset_source tar).mpr c.isOpen,
    c.isClosed.isCompact.image_of_continuousOn (s.symm.continuousOn.mono tar),?_,?_⟩,
    ⟨s d,h,s.left_inv l⟩,fun _ x => (back x).2⟩
  · rw [es]
    exact s.injOn.mono (back.trans left)
  rw [et]
  exact t.injOn.mono fun _ x => (back x).1.2

/-- The two stated hypotheses in Theorem B(b) in unit-space form. -/
theorem locallyCompact_ample_iff [CompactSpace X] [T2Space X] :
    (LocallyCompactSpace D ∧ E.Ample) ↔ ZeroDimensionalSpace X :=
  ⟨fun h => E.ample_iff.mp h.2,fun z =>
    ⟨E.ample_locallyCompact (E.ample_iff.mpr z),E.ample_iff.mpr z⟩⟩

end Paper9.Cut.Etale
