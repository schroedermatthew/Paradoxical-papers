import Paper9.GermProper

/-! §4.1. Saturated compact open neighborhoods on locally compact spaces. -/
open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.Germ

variable {X : Type} [TopologicalSpace X] {E : Tame X} {s u : Set X}
  [T2Space X] [LocallyCompactSpace X]

theorem clopen_sat (E : Tame X) [E.Proper] (hs : IsClopen s) :
    IsClopen (saturation E s) := by
  refine ⟨closed_sat hs.1,?_⟩
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨y,hy,r⟩
  obtain ⟨f,rfl,m⟩ := E.move _ _ r
  exact mem_of_superset (f.continuous.continuousAt (hs.2.mem_nhds hy))
    fun z hz => ⟨_,hz,m z⟩

theorem compact_open_sat (E : Tame X) [E.Proper] (hs : IsCompact s) (ho : IsOpen s) :
    IsCompact (saturation E s) ∧ IsOpen (saturation E s) :=
  ⟨compact_sat hs,(clopen_sat E ⟨hs.isClosed,ho⟩).2⟩

variable [ZeroDimensionalSpace X]

omit [T2Space X] in
theorem compact_clopen_between (hs : IsCompact s) (hu : IsOpen u) (h : s ⊆ u) :
    ∃ w, IsCompact w ∧ IsClopen w ∧ s ⊆ w ∧ w ⊆ u := by
  obtain ⟨K,hK,sk,ku⟩ := exists_compact_between hs hu h
  let V := {w : Set X | IsClopen w ∧ w ⊆ interior K}
  have sub : s ⊆ ⋃ w : V, w.val := by
    intro x hx
    obtain ⟨w,hw,hx',wk⟩ := isTopologicalBasis_isClopen.exists_subset_of_mem_open
      (sk hx) isOpen_interior
    exact mem_iUnion.mpr ⟨⟨w,hw,wk⟩,hx'⟩
  obtain ⟨t,st⟩ := hs.elim_finite_subcover (fun w : V => w.val) (fun w => w.property.1.2) sub
  have ht : IsClopen (⋃ w ∈ t, (w : V).val) := t.finite_toSet.isClopen_biUnion (fun w _ => w.property.1)
  have tk : (⋃ w ∈ t, (w : V).val) ⊆ K := iUnion₂_subset
    (fun w _ => w.property.2.trans interior_subset)
  exact ⟨_,hK.of_isClosed_subset ht.1 tk,ht,st,tk.trans ku⟩

theorem saturated_between [E.Proper] (hs : IsCompact s) (sat : Sat E univ s)
    (hu : IsOpen u) (h : s ⊆ u) :
    ∃ w, IsCompact w ∧ IsOpen w ∧ Sat E univ w ∧ s ⊆ w ∧ w ⊆ u := by
  obtain ⟨v,hv,cl,sv,vu⟩ := compact_clopen_between hs hu h
  have c := (clopen_sat E cl.compl).compl
  have sub : (saturation E vᶜ)ᶜ ⊆ v := by
    intro x hx
    by_contra hn
    exact hx ⟨x,hn,E.eqv.refl x⟩
  refine ⟨_,hv.of_isClosed_subset c.1 sub,c.2,?_,?_,sub.trans vu⟩
  · rintro x hx y _ r ⟨z,hz,ry⟩
    exact hx ⟨z,hz,E.eqv.trans r ry⟩
  · rintro x hx ⟨y,hy,r⟩
    exact hy (sv (sat hx (mem_univ _) r))

end Paper9.Germ
