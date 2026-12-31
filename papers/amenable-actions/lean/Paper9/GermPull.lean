import Paper9.GermDefs
import Mathlib.Topology.Connected.Clopen

/-! Pull a germ system back to a clopen piece in one coordinate. -/

open Set Filter Topology
noncomputable section
namespace Paper9.Germ

variable {X : Type} [TopologicalSpace X] {E : Tame X} {s u : Set X}

def change (a b f : H X) := (a.trans f).trans b.symm

theorem change_apply (a b f : H X) (x : X) : change a b f x = b.symm (f (a x)) := rfl

theorem on_adjust {T : Atlas E s} {f g a : H X} {x : X} (hg : T.has g x)
    (he : ∀ᶠ z in 𝓝 x, a (g z) = f (a z)) : T.has (adjust a f) x := by
  apply T.germ hg
  filter_upwards [he] with z hz
  exact a.injective (hz.trans (a.apply_symm_apply _).symm)

theorem closed_of_full (hs : IsClosed s) (P : H X → X → Prop)
    (ends : ∀ {f x}, P f x → x ∈ s ∧ f x ∈ s ∧ E.r x (f x))
    (full : ∀ x ∈ s, ∀ y ∈ s, E.r x y → Link P x y) :
    IsClosed {p : X × X | Link P p.1 p.2} := by
  have eq : {p : X × X | Link P p.1 p.2} = (s ×ˢ s) ∩ {p | E.r p.1 p.2} := by
    ext ⟨x,y⟩
    constructor
    · rintro ⟨f,h,hxy⟩; change f x = y at hxy; subst y
      exact ⟨⟨(ends h).1,(ends h).2.1⟩,(ends h).2.2⟩
    · rintro ⟨⟨hx,hy⟩,h⟩; exact full _ hx _ hy h
  rw [eq]
  exact (hs.prod hs).inter E.closed

def Atlas.pull (A : Atlas E s) (a : H X) (hu : IsClopen u)
    (into : ∀ x ∈ u, a x ∈ s) (move : ∀ x ∈ u, E.r x (a x)) : Atlas E u := by
  let P (f : H X) (x : X) := x ∈ u ∧ f x ∈ u ∧ A.has (adjust a.symm f) (a x)
  refine ⟨P,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro f x ⟨hx,hy,h⟩
    have r := (A.ends h).2.2
    simp only [adjust,Homeomorph.trans_apply,Homeomorph.symm_symm,Homeomorph.symm_apply_apply] at r
    exact ⟨hx,hy,E.eqv.trans (move _ hx) (E.eqv.trans r (E.eqv.symm (move _ hy)))⟩
  · intro x hx
    refine ⟨hx,hx, A.germ (A.refl (into x hx)) ?_⟩
    exact Eventually.of_forall fun y => (a.apply_symm_apply y).symm
  · rintro f x ⟨hx,hy,h⟩
    have h' := A.inv h
    simp only [adjust,Homeomorph.trans_apply,Homeomorph.symm_symm,Homeomorph.symm_apply_apply] at h'
    exact ⟨hy,by rwa [f.symm_apply_apply],h'⟩
  · rintro f g x ⟨hx,hy,h⟩ ⟨_,hz,k⟩
    refine ⟨hx,hz,?_⟩
    have c : A.has (adjust a.symm g) (adjust a.symm f (a x)) := by
      simpa [adjust] using k
    apply A.germ (A.comp h c)
    exact Eventually.of_forall fun y => by simp [adjust]
  · rintro f x ⟨hx,hy,h⟩
    filter_upwards [hu.2.mem_nhds hx,f.continuous.continuousAt (hu.2.mem_nhds hy),
      a.continuous.continuousAt.eventually (A.stable h)] with z hz hw h'
    exact ⟨hz,hw,h'⟩
  · rintro f g x ⟨hx,hy,h⟩ he
    refine ⟨hx,by rwa [← he.eq_of_nhds],A.germ h ?_⟩
    have h' : ∀ᶠ y in 𝓝 (a.symm (a x)), f y = g y := by rwa [a.symm_apply_apply]
    filter_upwards [a.symm.continuous.continuousAt.eventually h'] with z hz
    exact congrArg a hz
  · rintro f g x ⟨_,_,h⟩ ⟨_,_,k⟩ he
    have h' := A.unique h k (by simp [adjust,he])
    filter_upwards [a.continuous.continuousAt.eventually h'] with z hz
    simpa [adjust] using hz
  · have eq : {p : X × X | Link P p.1 p.2} =
        (u ×ˢ u) ∩ (fun p : X × X => (a p.1,a p.2)) ⁻¹' {p | A.rel p.1 p.2} := by
      ext ⟨x,y⟩
      constructor
      · rintro ⟨f,⟨hx,hy,h⟩,hxy⟩; change f x = y at hxy; subst y
        exact ⟨⟨hx,hy⟩,_,h,by simp [adjust]⟩
      · rintro ⟨⟨hx,hy⟩,f,h,e⟩
        change f (a x) = a y at e
        have ht : adjust a f x = y := by simp [adjust,e]
        exact ⟨_,⟨hx,by rwa [ht], A.germ h (Eventually.of_forall fun z => by simp [adjust])⟩,ht⟩
    rw [eq]
    exact (hu.1.prod hu.1).inter (A.closed.preimage
      ((a.continuous.comp continuous_fst).prodMk (a.continuous.comp continuous_snd)))

end Paper9.Germ
