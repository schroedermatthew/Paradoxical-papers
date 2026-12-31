import Paper9.AFMarks

/-! Exchange two clopen partial transversals inside the tower. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.AF

variable {X : Type} [TopologicalSpace X] {R : X → X → Prop} {A B C U : Set X}


theorem nearby (t : AFTower R) (hu : IsOpen U) (th : Thin R U) (f : X → X) {x : X}
    (h : ∀ᶠ z in 𝓝 x, f z ∈ U ∧ R z (f z)) : ContinuousAt f x := by
  obtain ⟨g,e,m⟩ := t.moves x (f x) h.self_of_nhds.2
  apply g.continuous.continuousAt.congr_of_eventuallyEq
  have hx : g x ∈ U := e.symm ▸ h.self_of_nhds.1
  filter_upwards [h,g.continuous.continuousAt (hu.mem_nhds hx)] with z hz hg
  exact th hz.1 hg (t.equiv.trans (t.equiv.symm hz.2) (m z))

variable [CompactSpace X] [T2Space X]

theorem exchange (t : AFTower R) (b : Mark R B) (c : IsClopen C)
    (tc : Thin R C) (d : Disjoint B C) :
    ∃ f : X ≃ₜ X, (∀ x, R x (f x)) ∧ (∀ x, f (f x) = x) ∧
      (∀ x ∈ C, f x ∈ B) ∧ (∀ x ∈ B, x ∈ sat R C → f x ∈ C) ∧
      ∀ x, x ∉ C → (x ∉ B ∨ x ∉ sat R C) → f x = x := by
  classical
  let A := B ∩ sat R C
  have ca : IsClopen A := b.cl.inter (sat_cl t c)
  have dis : Disjoint A C := d.mono_left inter_subset_left
  have pick (x : X) : ∃ y, R x y ∧ (x ∈ C → y ∈ A) ∧
      (x ∈ A → y ∈ C) ∧ (x ∉ A ∪ C → y = x) := by
    by_cases h : x ∈ A ∪ C
    · rcases h with h|h
      · obtain ⟨y,hy,r⟩ := h.2
        exact ⟨y,r,fun hn => (disjoint_left.mp dis h hn).elim,fun _ => hy,
          fun hn => (hn (.inl h)).elim⟩
      · obtain ⟨y,hy,r⟩ := b.hit x
        exact ⟨y,r,fun _ => ⟨hy,⟨x,h,t.equiv.symm r⟩⟩,
          fun hn => (disjoint_left.mp dis hn h).elim,fun hn => (hn (.inr h)).elim⟩
    · exact ⟨x,t.equiv.refl _,fun hx => (h (.inr hx)).elim,fun hx => (h (.inl hx)).elim,
        fun _ => rfl⟩
  choose f m toA toC out using pick
  have invol : Function.Involutive f := by
    intro x
    by_cases h : x ∈ A ∪ C
    · have r := t.equiv.symm (t.equiv.trans (m x) (m (f x)))
      rcases h with h|h
      · exact b.thin (toA _ (toC _ h)).1 h.1 r
      · exact tc (toC _ (toA _ h)) h r
    · rw [out _ h,out _ h]
  have cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases h : x ∈ A ∪ C
    · rcases h with h|h
      · apply nearby t c.2 tc
        filter_upwards [ca.2.mem_nhds h] with z hz using ⟨toC z hz,m z⟩
      · apply nearby t b.cl.2 b.thin
        filter_upwards [c.2.mem_nhds h] with z hz using ⟨(toA z hz).1,m z⟩
    · apply continuousAt_id.congr_of_eventuallyEq
      filter_upwards [(ca.1.union c.1).isOpen_compl.mem_nhds h] with z hz using out z hz
  let g : X ≃ₜ X := ⟨⟨f,f,invol,invol⟩,cont,cont⟩
  refine ⟨g,m,invol,fun x h => (toA x h).1,fun x h k => toC x ⟨h,k⟩,?_⟩
  intro x h k
  exact out _ (fun hx => hx.elim (fun y => k.elim (fun z => z y.1) (fun z => z y.2)) h)

end Paper9.AF
