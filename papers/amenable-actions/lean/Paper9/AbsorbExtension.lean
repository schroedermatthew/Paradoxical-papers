import Paper9.AbsorbLimit

/-! §6.3, Theorem 15. Extend a homeomorphism of closed sparse
sets by alternating finite class interchanges. This proves the
needed extension theorem without an external hypothesis. -/

open Set
namespace Paper9.Absorb
variable {X : Type} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [PerfectSpace X] [TotallyDisconnectedSpace X]

theorem theorem15 : SparseExtension X := by
  intro R hr K L ck _ sk sl h
  let : CompactSpace K := isCompact_iff_compactSpace.mp ck.isCompact
  obtain ⟨A,zero⟩ := exhaustion_zero hr.af
  let x (i : K) := i.val
  let y (i : K) := (h i).val
  have sx : Sparse R (range x) := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact sk i.property j.property
  have sy : Sparse R (range y) := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact sl (h i).property (h j).property
  obtain ⟨r⟩ := Middle.path hr zero continuous_subtypeVal
    (continuous_subtypeVal.comp h.continuous) Subtype.val_injective
    (Subtype.val_injective.comp h.injective) sx sy
  obtain ⟨H,e⟩ := r.homeo
  exact ⟨H,fun i => (e (x i)).unique (Middle.Path.Link.original r i),
    fun z w => ⟨(e z).maps (e w),(e z).flip.maps (e w).flip⟩⟩

end Paper9.Absorb
