import Paper7.Spare

/-! # Paper 7, §3.6. Joining two disjoint parts of a spare copy

Insert the first part, then shift the whole result by the second
insertion. Each insertion covers the entire space, so the composite
is already a bijection. The Borel injection theorem gives its Borel inverse.
-/

noncomputable section
open Set Function Classical
namespace Paper7.Unrestricted
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

/-- A Borel bijection of X and an additional part S onto X, within orbits. -/
def Room (G : Type) [Group G] [MulAction G X] (S : Set X) : Prop :=
  ∃ u v : X → X, Measurable u ∧ Measurable v ∧ Injective u ∧ Set.InjOn v S ∧
    (∀ x y, y ∈ S → u x ≠ v y) ∧ (∀ x, ∃ g : G, g • x = u x) ∧
    (∀ x, ∃ g : G, g • x = v x) ∧ (∀ y, y ∈ range u ∨ y ∈ v '' S)

omit [MeasurableSpace X] in
private theorem compose_moves {u v : X → X}
    (hu : ∀ x, ∃ g : G, g • x = u x) (hv : ∀ x, ∃ g : G, g • x = v x)
    (x : X) : ∃ g : G, g • x = v (u x) := by
  obtain ⟨g,eg⟩ := hu x
  obtain ⟨h,eh⟩ := hv (u x)
  exact ⟨h*g,by rw [mul_smul,eg,eh]⟩

/-- The two parts may use intersecting ranges in their separate constructions. -/
theorem merge {S : Set X} (hs : MeasurableSet S) (a : Room G S) (b : Room G Sᶜ) :
    ∃ f : X × Fin 2 → X, Measurable f ∧ Bijective f ∧ ∀ p, ∃ g : G, g • p.1 = f p := by
  obtain ⟨u,v,mu,mv,iu,iv,d,ou,ov,cu⟩ := a
  obtain ⟨w,t,mw,mt,iw,it,e,ow,ot,cw⟩ := b
  let r := fun x => if x ∈ S then w (v x) else t x
  have mr : Measurable r := Measurable.ite hs (mw.comp mv) mt
  have ir : Injective r := by
    intro x y h
    unfold r at h
    split_ifs at h with hx hy hy
    · exact iv hx hy (iw h)
    · exact (e _ _ hy h).elim
    · exact (e _ _ hx h.symm).elim
    · exact it hx hy h
  have dis (x y : X) : w (u x) ≠ r y := by
    unfold r
    split
    · exact fun eq => d x y ‹y ∈ S› (iw eq)
    · exact e _ _ ‹y ∉ S›
  let f := fun p : X × Fin 2 => if p.2 = 0 then w (u p.1) else r p.1
  refine ⟨f,Measurable.ite (measurable_snd (MeasurableSet.singleton 0))
    ((mw.comp mu).comp measurable_fst) (mr.comp measurable_fst),⟨?_,?_⟩,?_⟩
  · rintro ⟨x,i⟩ ⟨y,j⟩ h
    change (if i = 0 then w (u x) else r x) = (if j = 0 then w (u y) else r y) at h
    split_ifs at h with hi hj hj
    · exact Prod.ext (iu (iw h)) (hi.trans hj.symm)
    · exact (dis _ _ h).elim
    · exact (dis _ _ h.symm).elim
    · exact Prod.ext (ir h) (by change i = j; omega)
  · intro y
    rcases cw y with ⟨z,rfl⟩|⟨x,hx,rfl⟩
    · rcases cu z with ⟨x,rfl⟩|⟨x,hx,rfl⟩
      · exact ⟨(x,0),by simp [f]⟩
      · exact ⟨(x,1),by simp [f,r,hx]⟩
    · exact ⟨(x,1),by simp [f,r,show x ∉ S from hx]⟩
  · intro p
    unfold f r
    split_ifs
    · exact compose_moves ou ow _
    · exact compose_moves ov ow _
    · exact ot _

/-- Retain the given map and certify the inverse. -/
theorem onto [StandardBorelSpace X] {f : X × Fin 2 → X}
    (mf : Measurable f) (bij : Bijective f) (step : ∀ p, ∃ g : G, g • p.1 = f p) :
    ∃ w : X × Fin 2 ≃ᵐ X, ∀ p, ∃ g : G, g • p.1 = w p := by
  let E := Equiv.ofBijective f bij
  have ms : Measurable E.symm := by
    intro t ht
    have eq : E.symm ⁻¹' t = E '' t := by
      ext y
      exact ⟨fun hy => ⟨E.symm y,hy,E.apply_symm_apply _⟩,
        by rintro ⟨p,hp,rfl⟩; simpa using hp⟩
    rw [eq]
    exact (mf.measurableEmbedding bij.1).measurableSet_image' ht
  exact ⟨⟨E,mf,ms⟩,step⟩

end Paper7.Unrestricted
