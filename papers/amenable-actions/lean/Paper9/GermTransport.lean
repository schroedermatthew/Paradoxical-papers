import Paper9.GermCoordinates

/-! The change of coordinates from the induction hypothesis gives the
required change of coordinates on every level at once. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.Germ

variable {X : Type} [TopologicalSpace X] {E : Tame X} {s u : Set X}

variable {v : Set X} {J : Type} {A : Atlas E s} {L : Levels E u v J}

namespace Levels

def restriction (L : Levels E u v J) (vs : v ⊆ s) (A : Atlas E s) (j : J) : Atlas E u :=
  A.pull (L.t j) L.base (fun x hx => vs (L.into _ x hx)) (fun _ _ => L.move _ _)

theorem pull_chart (vs : v ⊆ s) {j : J} {x y} (hx : x ∈ u) (hy : y ∈ u)
    {f : H X} (h : A.has f (L.t j x)) (e : f (L.t j x) = L.t j y) :
    (L.restriction vs A j).has (adjust (L.t j) f) x := by
  refine ⟨hx,?_,A.germ h ?_⟩
  · simpa [adjust,e] using hy
  · exact Eventually.of_forall fun z => by simp [adjust]

end Levels

namespace Links
variable (C : Links A L)
variable {T : Atlas E u} (ht : T.Full) (vs : v ⊆ s) (a : H X) (τ : J → H X)
  (hc : ∀ j, Compatible (L.restriction vs A j) T (τ j))
  (ha : ∀ j x, x ∈ u → a (L.t j x) = C.c j (L.t (C.r j) (τ (C.r j) x)))

include hc ha in
theorem identify {j k : J} {z w} (hz : z ∈ u) (hw : w ∈ u) {f : H X}
    (hf : A.has f (a (L.t j z))) (e : f (a (L.t j z)) = a (L.t k w)) :
    ∃ g : H X, T.has g z ∧ g z = w ∧
      ∀ t, a (L.t k (g t)) = f (a (L.t j t)) ∨ (t ∉ u ∨ g t ∉ u) := by
  have keep (r : J) (x : X) (hx : x ∈ u) := supported (hc r).2.1 hx
  rw [ha _ _ hz] at hf e
  rw [ha _ _ hw] at e
  have same := C.agree j k _ _ (keep _ _ hz) (keep _ _ hw) ⟨f,hf,e⟩
  rw [← same] at e
  let F := ((C.c j).trans f).trans (C.c k).symm
  have hF : A.has F (L.t (C.r j) (τ (C.r j) z)) := by
    have hk := A.inv (C.chart k _ (keep (C.r j) _ hw))
    rw [← same,← e] at hk
    exact A.comp (A.comp (C.chart j _ (keep _ _ hz)) hf) hk
  have eF : F (L.t (C.r j) (τ (C.r j) z)) = L.t (C.r j) (τ (C.r j) w) := by
    simp [F,e]
  let g := adjust (τ (C.r j)) (adjust (L.t (C.r j)) F)
  have hg : T.has g z := (hc (C.r j)).2.2
    (Levels.pull_chart vs (keep _ _ hz) (keep _ _ hw) hF eF)
  refine ⟨g,hg,by simp [g,adjust,eF],?_⟩
  intro t
  by_cases hu : t ∈ u
  · by_cases hv : g t ∈ u
    · left
      rw [ha k _ hv,ha j _ hu,← same]
      simp [g,adjust,F]
    · exact .inr (.inr hv)
  · exact .inr (.inl hu)

include hc ha in
theorem transport (ht : T.Full) (ao : ∀ x ∉ v, a x = x) {f : H X} {x}
    (hx : x ∈ v) (hy : f (a x) ∈ v) (h : A.has f (a x)) :
    (L.extend T ht).has (adjust a f) x := by
  obtain ⟨j,z,hz,rfl⟩ := L.cover x hx
  have h' : a.symm (f (a (L.t j z))) ∈ v := by
    by_contra hn
    have := ao _ hn
    rw [a.apply_symm_apply] at this
    exact hn (this ▸ hy)
  obtain ⟨k,w,hw,e⟩ := L.cover _ h'
  have e' : f (a (L.t j z)) = a (L.t k w) := by rw [e,a.apply_symm_apply]
  obtain ⟨g,hg,_,eq⟩ := C.identify vs a τ hc ha hz hw h e'
  have gl : (L.extend T ht).has (L.lift j k g) (L.t j z) := L.has_lift T j k hg
  apply on_adjust gl
  have he : ∀ᶠ t in 𝓝 z, a (L.lift j k g (L.t j t)) = f (a (L.t j t)) := by
    filter_upwards [T.stable hg] with t ht'
    obtain ⟨h₁,h₂,_⟩ := T.ends ht'
    rw [L.lift_apply]
    exact (eq t).resolve_right (not_or.mpr ⟨not_not.mpr h₁,not_not.mpr h₂⟩)
  have he' : ∀ᶠ t in 𝓝 ((L.t j).symm (L.t j z)),
      a (L.lift j k g (L.t j t)) = f (a (L.t j t)) := by rwa [Homeomorph.symm_apply_apply]
  filter_upwards [(L.t j).symm.continuous.continuousAt.eventually he'] with y hy'
  simpa using hy'

include hc C in
theorem resolve [T2Space X] [LocallyCompactSpace X] [E.Proper] (ht : T.Full) :
    ∃ b : H X, (∀ x, E.r x (b x)) ∧ (∀ x ∉ v, b x = x) ∧
      ∀ {f : H X} {x}, x ∈ v → f (b x) ∈ v → A.has f (b x) → (L.extend T ht).has (adjust b f) x := by
  let d (j : J) := ((τ (C.r j)).trans (L.t (C.r j))).trans (C.c j)
  have keep (j : J) (z) (hz : z ∈ u) := supported (hc (C.r j)).2.1 hz
  have mv (j z) (hz : z ∈ u) : E.r z (d j z) :=
    E.eqv.trans ((hc (C.r j)).1 z) (E.eqv.trans (L.move _ _)
      (A.ends (C.chart j _ (keep j _ hz))).2.2)
  obtain ⟨b,mb,ob,ab⟩ := L.coordinates d (fun j _ hz => C.target j _ (keep j _ hz)) mv
  exact ⟨b,mb,ob,C.transport vs b τ hc ab ht ob⟩

end Links

theorem resolve_levels [T2Space X] [LocallyCompactSpace X] [E.Proper] {I : Type} [Finite I] [Finite J]
    (F : I → Atlas E s) (L : Levels E u v J) (vs : v ⊆ s)
    (C : ∀ i, Links (F i) L) (ind : Common E u) : Resolved F v := by
  obtain ⟨T,ht,hc⟩ := ind fun p : I × J => L.restriction vs (F p.1) p.2
  refine ⟨L.extend T ht,L.full T ht,?_⟩
  intro i
  choose τ hτ using fun j => hc (i,j)
  exact (C i).resolve vs τ hτ ht

end Paper9.Germ
