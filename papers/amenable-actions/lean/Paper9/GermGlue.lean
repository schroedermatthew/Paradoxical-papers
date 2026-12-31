import Paper9.GermPieces

/-! Gluing selected germs across the singleton stratum. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.Germ

variable {X : Type} [TopologicalSpace X] {E : Tame X} {s u : Set X}

variable {J : Type} (P : Pieces E s J)

theorem Pieces.glue_atlas (hs : IsClopen s) (T : ∀ j, Atlas E (P.u j))
    (full : ∀ j, (T j).Full) :
    ∃ B : Atlas E s, B.Full ∧ ∀ j f x, x ∈ P.w j → (T j).has f x → B.has f x := by
  let L (f : H X) (x : X) := (x ∈ s ∧ f =ᶠ[𝓝 x] id) ∨ ∃ j, x ∈ P.w j ∧ (T j).has f x
  have ends : ∀ {f x}, L f x → x ∈ s ∧ f x ∈ s ∧ E.r x (f x) := by
    rintro f x (⟨hx,he⟩|⟨j,_,h⟩)
    · rw [he.eq_of_nhds]; exact ⟨hx,hx,E.eqv.refl _⟩
    · obtain ⟨hx,hy,r⟩ := (T j).ends h
      exact ⟨P.us j hx,P.us j hy,r⟩
  have inside {j x f} (hx : x ∈ P.w j) (h : L f x) : (T j).has f x := by
    rcases h with ⟨_,he⟩|⟨k,hk,g⟩
    · exact (T j).germ ((T j).refl (P.ws j hx)) he.symm
    · rwa [P.disj hx hk]
  have remains {j x f} (hx : x ∈ P.w j) (h : L f x) : f x ∈ P.w j :=
    P.sat j hx (ends h).2.1 (ends h).2.2
  have outside {x f} (hx : ¬ ∃ j, x ∈ P.w j) (h : L f x) : f =ᶠ[𝓝 x] id :=
    (h.resolve_right fun ⟨j,hj,_⟩ => hx ⟨j,hj⟩).2
  have spans : ∀ x ∈ s, ∀ y ∈ s, E.r x y → Link L x y := by
    intro x hx y hy r
    by_cases e : x = y
    · exact ⟨Homeomorph.refl X,.inl ⟨hx,EventuallyEq.rfl⟩,e⟩
    obtain ⟨j,hj⟩ := P.cover hx hy r e
    obtain ⟨f,hf,e⟩ := full j x (P.ws _ hj) y (P.ws _ (P.sat _ hj hy r)) r
    exact ⟨f,.inr ⟨j,hj,hf⟩,e⟩
  refine ⟨⟨L,ends,fun hx => .inl ⟨hx,EventuallyEq.rfl⟩,?_,?_,?_,?_,?_,
    closed_of_full hs.1 L ends spans⟩,spans,fun j f x hx h => .inr ⟨j,hx,h⟩⟩
  · intro f x h
    by_cases hx : ∃ j, x ∈ P.w j
    · obtain ⟨j,hj⟩ := hx
      exact .inr ⟨j,remains hj h,(T j).inv (inside hj h)⟩
    have he := outside hx h
    refine .inl ⟨(ends h).2.1,?_⟩
    rw [he.eq_of_nhds]
    filter_upwards [he] with z hz
    exact f.injective ((f.apply_symm_apply z).trans hz.symm)
  · intro f g x h k
    by_cases hx : ∃ j, x ∈ P.w j
    · obtain ⟨j,hj⟩ := hx
      exact .inr ⟨j,hj,(T j).comp (inside hj h) (inside (remains hj h) k)⟩
    have he := outside hx h
    have he' := outside hx (show L g x by simpa only [he.eq_of_nhds,id_eq] using k)
    refine .inl ⟨(ends h).1,?_⟩
    filter_upwards [he,he'] with z hz hw
    exact (congrArg g hz).trans hw
  · rintro f x (⟨hx,he⟩|⟨j,hj,h⟩)
    · filter_upwards [hs.2.mem_nhds hx,he.eventuallyEq_nhds] with z hz h'
      exact .inl ⟨hz,h'⟩
    · filter_upwards [(P.wc j).mem_nhds hj,(T j).stable h] with z hz h'
      exact .inr ⟨j,hz,h'⟩
  · rintro f g x (⟨hx,he⟩|⟨j,hj,h⟩) eq
    · exact .inl ⟨hx,eq.symm.trans he⟩
    · exact .inr ⟨j,hj,(T j).germ h eq⟩
  · intro f g x h k e
    by_cases hx : ∃ j, x ∈ P.w j
    · obtain ⟨j,hj⟩ := hx
      exact (T j).unique (inside hj h) (inside hj k) e
    exact (outside hx h).trans (outside hx k).symm

variable [T2Space X] [LocallyCompactSpace X] [E.Proper] [ZeroDimensionalSpace X]

theorem Pieces.resolve (hs : IsClopen s) {I : Type} (A : I → Atlas E s)
    (res : ∀ j, Resolved A (P.u j)) :
    ∃ T : Atlas E s, T.Full ∧ ∀ i, ∃ a : H X, Compatible (A i) T a := by
  choose T ht ha using res
  obtain ⟨B,hb,hbt⟩ := P.glue_atlas hs T ht
  refine ⟨B,hb,?_⟩
  intro i
  choose a move off inT using fun j => ha j i
  obtain ⟨b,mb,ob,ab⟩ := P.glue_map hs a move off
  have out (x) (hx : x ∉ s) : b x = x := ob _ fun ⟨j,hj⟩ => hx (P.us _ (P.ws _ hj))
  refine ⟨b,mb,out,?_⟩
  intro f x h
  obtain ⟨hx,hy,r⟩ := (A i).ends h
  have xs : x ∈ s := by by_contra hn; apply hn; rwa [out x hn] at hx
  have r' := E.eqv.trans (mb x) r
  by_cases h' : ∃ j, x ∈ P.w j
  · obtain ⟨j,hj⟩ := h'
    have fy := P.ws _ (P.sat j hj hy r')
    rw [ab _ _ hj] at h fy
    let g := adjust (a j) f
    have hg : B.has g x := hbt j _ _ hj (inT j (P.ws j hj) fy h)
    have gy := P.sat j hj (B.ends hg).2.1 (B.ends hg).2.2
    apply on_adjust hg
    filter_upwards [(P.wc j).mem_nhds hj,g.continuous.continuousAt ((P.wc j).mem_nhds gy)]
      with z hz hw
    rw [ab j z hz,ab j (g z) hw]
    exact (a j).apply_symm_apply _
  · have he : f (b x) = b x := by
      rw [ob x h'] at hy r' ⊢
      exact Eq.symm (by by_contra hn; exact h' (P.cover xs hy r' hn))
    apply on_adjust (B.refl xs)
    filter_upwards [b.continuous.continuousAt.eventually ((A i).fixed h he)] with z hz using hz.symm

end Paper9.Germ
