import Paper9.GermCompact

/-! Global charts by a clopen transposition, and a countable
subfamily by separating the target in its finite class. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.Germ

variable {X : Type} [TopologicalSpace X] {E : Tame X} {s u : Set X}

variable {f : H X}

theorem clopen_image (f : H X) (hu : IsClopen u) : IsClopen (f '' u) :=
  ⟨f.isClosedMap _ hu.1,f.isOpenMap _ hu.2⟩

theorem swap_chart {x} (hx : x ∈ u) (hu : IsClopen u) (hd : Disjoint u (f '' u))
    {A : Atlas E univ} (hf : ∀ z ∈ u, A.has f z) :
    ∃ g : H X, g x = f x ∧ ∀ z, A.has g z := by
  classical
  let b (z) := if z ∈ u then f z else if z ∈ f '' u then f.symm z else z
  have left (z) (h : z ∈ u) : b z = f z := ite_eq_left h
  have right (z) (h : z ∈ f '' u) : b z = f.symm z := by
    have hn : z ∉ u := fun hz => disjoint_left.mp hd hz h
    unfold b; rw [ite_eq_right hn,ite_eq_left h]
  have out (z) (h : z ∉ u ∪ f '' u) : b z = z := by
    unfold b; rw [ite_eq_right (show z ∉ u from fun a => h (.inl a)),
      ite_eq_right (show z ∉ f '' u from fun a => h (.inr a))]
  have invol : Function.Involutive b := by
    intro z
    by_cases h : z ∈ u ∪ f '' u
    · rcases h with h|h
      · rw [left _ h,right _ (mem_image_of_mem _ h),f.symm_apply_apply]
      · obtain ⟨w,hw,rfl⟩ := h
        rw [right _ (mem_image_of_mem _ hw),f.symm_apply_apply,left _ hw]
    · rw [out _ h,out _ h]
  have loc (z : X) : ∃ a : H X, A.has a z ∧ b =ᶠ[𝓝 z] a := by
    by_cases h : z ∈ u ∪ f '' u
    · rcases h with h|h
      · refine ⟨f,hf _ h,?_⟩
        filter_upwards [hu.2.mem_nhds h] with w hw using left _ hw
      · obtain ⟨w,hw,rfl⟩ := h
        refine ⟨_,A.inv (hf w hw),?_⟩
        filter_upwards [(clopen_image f hu).2.mem_nhds (mem_image_of_mem _ hw)]
          with z hz using right _ hz
    · refine ⟨_,A.refl (mem_univ _),?_⟩
      filter_upwards [(hu.1.union (clopen_image f hu).1).isOpen_compl.mem_nhds h]
        with w hw using out _ hw
  have hb : Continuous b := continuous_iff_continuousAt.mpr fun z => by
    obtain ⟨a,_,e⟩ := loc z
    exact a.continuous.continuousAt.congr_of_eventuallyEq e
  let g : H X := ⟨⟨b,b,invol,invol⟩,hb,hb⟩
  refine ⟨g,left _ hx,?_⟩
  intro z
  obtain ⟨a,ha,e⟩ := loc z
  exact A.germ ha e.symm

variable [T2Space X] [ZeroDimensionalSpace X]

theorem global_chart {A : Atlas E univ} (h : A.Full) (x y : X) (r : E.r x y) :
    ∃ g : H X, g x = y ∧ ∀ z, A.has g z := by
  by_cases e : x = y
  · exact ⟨Homeomorph.refl X,e,fun _ => A.refl (mem_univ _)⟩
  obtain ⟨f,hf,rfl⟩ := h x (mem_univ _) y (mem_univ _) r
  obtain ⟨V,W,hv,hw,xv,yw,d⟩ := t2_separation e
  obtain ⟨B,hb,xb,b⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp
    (inter_mem (A.stable hf) (inter_mem (hv.mem_nhds xv) (f.continuous.continuousAt (hw.mem_nhds yw))))
  refine swap_chart xb hb (Disjoint.mono (fun _ h => (b h).2.1) ?_ d) (fun _ h => (b h).1)
  rintro _ ⟨z,hz,rfl⟩
  exact (b hz).2.2

theorem chart_cover [SecondCountableTopology X] {A : Atlas E univ} (h : A.Full) :
    ∃ D : Set (H X), D.Countable ∧ (∀ f ∈ D, ∀ x, A.has f x) ∧
      ∀ x y, E.r x y → ∃ f ∈ D, f x = y := by
  classical
  obtain ⟨B,_,cb,basis⟩ := (isTopologicalBasis_isClopen (X := X)).exists_countable
  let : Countable B := cb.to_subtype
  let P (p : B × B) (f : H X) := (∀ x, A.has f x) ∧ MapsTo f p.1.val p.2.val
  let J := {p : B × B | ∃ f, P p f}
  choose g hg using fun j : J => j.2
  refine ⟨range g,countable_range _,?_,?_⟩
  · rintro _ ⟨j,rfl⟩; exact (hg j).1
  · intro x y r
    obtain ⟨f,hf,ha⟩ := global_chart h x y r
    obtain ⟨V,vb,yv,v⟩ := basis.exists_subset_of_mem_open
      (show y ∈ ({z | E.r x z} \ {y})ᶜ from fun hn => hn.2 rfl)
      ((E.fin x).sdiff.isClosed.isOpen_compl)
    obtain ⟨U,ub,xu,u⟩ := basis.exists_subset_of_mem_open
      (show x ∈ f ⁻¹' V from by simpa only [mem_preimage,hf] using yv)
      ((basis.isOpen vb).preimage f.continuous)
    let j : J := ⟨(⟨U,ub⟩,⟨V,vb⟩),f,ha,u⟩
    refine ⟨g j,mem_range_self _,?_⟩
    by_contra ne
    exact v ((hg j).2 xu) ⟨(A.ends ((hg j).1 x)).2.2,ne⟩

end Paper9.Germ
