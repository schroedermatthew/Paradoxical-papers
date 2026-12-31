import Paper9.GermCompact

/-! Lift a full system on one base through disjoint levels. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.Germ

variable {X : Type} [TopologicalSpace X] {E : Tame X} {s u : Set X}


variable {v : Set X} {J : Type}

structure Levels (E : Tame X) (u v : Set X) (J : Type) where
  base : IsClopen u
  total : IsClopen v
  t : J → H X
  move : ∀ j x, E.r x (t j x)
  into : ∀ j x, x ∈ u → t j x ∈ v
  cover : ∀ y ∈ v, ∃ j x, x ∈ u ∧ t j x = y
  disj : ∀ {j k x y}, x ∈ u → y ∈ u → t j x = t k y → j = k

namespace Levels
variable (L : Levels E u v J) (T : Atlas E u)

def has (f : H X) (x : X) := ∃ j k, T.has (change (L.t j) (L.t k) f) ((L.t j).symm x)

def lift (j k : J) (g : H X) := change (L.t j).symm (L.t k).symm g

theorem lift_apply (j k : J) (g : H X) (z : X) : L.lift j k g (L.t j z) = L.t k (g z) := by
  simp [lift,change]

theorem has_lift (j k : J) {g : H X} {z} (h : T.has g z) :
    L.has T (L.lift j k g) (L.t j z) := by
  refine ⟨j,k,?_⟩
  rw [(L.t j).symm_apply_apply]
  apply T.germ h
  exact Eventually.of_forall fun w => by simp [lift,change]

theorem left {j k f x} (h : T.has (change (L.t j) (L.t k) f) ((L.t j).symm x)) :
    (L.t j).symm x ∈ u := (T.ends h).1

theorem right {j k f x} (h : T.has (change (L.t j) (L.t k) f) ((L.t j).symm x)) :
    (L.t k).symm (f x) ∈ u := by simpa [change] using (T.ends h).2.1

theorem at_level (j : J) {x} (hx : (L.t j).symm x ∈ u) : x ∈ v := by
  simpa using L.into j _ hx

theorem ends {f x} (h : L.has T f x) : x ∈ v ∧ f x ∈ v ∧ E.r x (f x) := by
  obtain ⟨j,k,h⟩ := h
  refine ⟨L.at_level j (L.left T h),L.at_level k (L.right T h),?_⟩
  have r := E.eqv.trans (E.eqv.symm (L.move j _))
    (E.eqv.trans (T.ends h).2.2 (L.move k _))
  simpa [change] using r

theorem same {j k x} (hx : (L.t j).symm x ∈ u) (hy : (L.t k).symm x ∈ u) : j = k :=
  L.disj hx hy (by simp)

theorem full (ht : T.Full) : ∀ x ∈ v, ∀ y ∈ v, E.r x y → Link (L.has T) x y := by
  intro x hx y hy r
  obtain ⟨j,z,hz,rfl⟩ := L.cover _ hx
  obtain ⟨k,w,hw,rfl⟩ := L.cover _ hy
  obtain ⟨g,hg,e⟩ := ht _ hz _ hw (E.eqv.trans (L.move j z)
    (E.eqv.trans r (E.eqv.symm (L.move k w))))
  exact ⟨_,L.has_lift T j k hg,by rw [L.lift_apply,e]⟩

def extend (ht : T.Full) : Atlas E v := by
  refine ⟨L.has T,L.ends T,?_,?_,?_,?_,?_,?_,closed_of_full L.total.1 _ (L.ends T) (L.full T ht)⟩
  · intro x hx
    obtain ⟨j,z,hz,rfl⟩ := L.cover _ hx
    refine ⟨j,j,?_⟩
    rw [(L.t j).symm_apply_apply]
    exact T.germ (T.refl hz) (Eventually.of_forall fun w => by simp [change])
  · rintro f x ⟨j,k,h⟩
    refine ⟨k,j,?_⟩
    have hi := T.inv h
    simp only [change,Homeomorph.trans_apply,Homeomorph.apply_symm_apply] at hi
    exact hi
  · rintro f g x ⟨j,k,h⟩ ⟨m,n,h'⟩
    have e := L.same (L.right T h) (L.left T h')
    subst m
    refine ⟨j,n,?_⟩
    have hi : T.has (change (L.t k) (L.t n) g)
        (change (L.t j) (L.t k) f ((L.t j).symm x)) := by simpa [change] using h'
    exact T.germ (T.comp h hi) (Eventually.of_forall fun w => by simp [change])
  · rintro f x ⟨j,k,h⟩
    filter_upwards [(L.t j).symm.continuous.continuousAt.eventually (T.stable h)] with y hy
    exact ⟨j,k,hy⟩
  · rintro f g x ⟨j,k,h⟩ e
    refine ⟨j,k,T.germ h ?_⟩
    have e' : f =ᶠ[𝓝 (L.t j ((L.t j).symm x))] g := by rwa [Homeomorph.apply_symm_apply]
    filter_upwards [(L.t j).continuous.continuousAt.eventually e'] with y hy
    exact congrArg (L.t k).symm hy
  · rintro f g x ⟨j,k,h⟩ ⟨m,n,h'⟩ e
    have ej := L.same (L.left T h) (L.left T h')
    have ek := L.same (L.right T h) (show (L.t n).symm (f x) ∈ u by rw [e]; exact L.right T h')
    subst m n
    have he := T.unique h h' (by simp [change,e])
    filter_upwards [(L.t j).symm.continuous.continuousAt.eventually he] with y hy
    simpa [change] using hy

end Levels
end Paper9.Germ
