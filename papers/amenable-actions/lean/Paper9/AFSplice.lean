import Paper9.AFCycle

/-! Splicing cycles. If all but one edge of a finite cycle lie
in an equivalence relation, the last edge lies there too. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.AF

variable {X : Type} [TopologicalSpace X] {R : X → X → Prop} {A B C U : Set X}

variable {P : X → X → Prop} {T : X ≃ₜ X}

variable [CompactSpace X] [ZeroDimensionalSpace X]

theorem finite (t : AFTower R) (x : X) : {y | R x y}.Finite := by
  obtain ⟨D,hd,all⟩ := cover t
  have fin : (⋃ V ∈ (D : Set (Set X)), V ∩ {y | R x y}).Finite := by
    apply D.finite_toSet.biUnion
    intro V hv
    exact Set.Subsingleton.finite (fun _ a _ b => (hd V hv).2 a.1 b.1
      (t.equiv.trans (t.equiv.symm a.2) b.2))
  apply fin.subset
  intro z h
  obtain ⟨V,hv,zv⟩ := all z
  exact mem_iUnion₂.mpr ⟨V,hv,zv,h⟩

theorem all_but_one (t : AFTower R) (m : ∀ z, R z (T z)) (c : Cycle R univ T)
    {x y e : X} (r : R x y) (S : X → X → Prop) (eq : Equivalence S)
    (keep : ∀ z, R x z → z ≠ e → S z (T z)) : S x y := by
  refine c x S eq ?_ _ (mem_univ _) _ (mem_univ _) (t.equiv.refl _) r
  intro z _ rz
  by_cases ne : z = e
  · subst z
    by_contra bad
    let V := {w | R x w ∧ S (T e) w}
    have fin : V.Finite := (finite t x).subset fun _ h => h.1
    have into : MapsTo T V V := by
      intro w hw
      have hn : w ≠ e := fun h => bad (by rw [h] at hw; exact eq.symm hw.2)
      exact ⟨t.equiv.trans hw.1 (m w),eq.trans hw.2 (keep w hw.1 hn)⟩
    have onto := ((fin.injOn_iff_bijOn_of_mapsTo into).mp T.injective.injOn).2.2
    obtain ⟨w,hw,he⟩ := onto (show T e ∈ V from ⟨t.equiv.trans rz (m e),eq.refl _⟩)
    have he' := T.injective he
    subst w
    exact bad (eq.symm hw.2)
  · exact keep z rz ne

theorem splice (t : AFTower R) (p : AFTower P) (le : ∀ x y, R x y → P x y)
    (m : ∀ z, R z (T z)) (c : Cycle R univ T) (h : Mark R U)
    {F} (f : Tour P A B U F) : Cycle P univ (F.trans T) := by
  intro x S eq link
  have old (a b) (ha : P x a) (r : R a b) : S a b := by
    obtain ⟨z,hz,rz⟩ := h.hit a
    apply all_but_one t m c (e := z) r S eq
    intro w rw ne
    have out := f.out w (fun hw => ne (h.thin hw hz (t.equiv.trans (t.equiv.symm rw) rz)))
    have e : S w (T (F w)) := link w (mem_univ _) (p.equiv.trans ha (le _ _ rw))
    rwa [out] at e
  have new' (a) (_ : a ∈ U) (ha : P x a) : S a (F a) := by
    have hb := p.equiv.trans ha (f.move a)
    exact eq.trans (link a (mem_univ _) ha) (eq.symm (old _ _ hb (m (F a))))
  intro y _ z _ hy hz
  obtain ⟨v,hv,rv⟩ := h.hit y
  obtain ⟨w,hw,rw⟩ := h.hit z
  exact eq.trans (old _ _ hy rv) (eq.trans (f.cycle x S eq new' v hv w hw
    (p.equiv.trans hy (le _ _ rv)) (p.equiv.trans hz (le _ _ rw))) (eq.symm (old _ _ hz rw)))

variable [T2Space X]

omit [ZeroDimensionalSpace X] in
theorem switch (t : AFTower R) (a : Mark R A) (b : Mark R B) (c : IsClopen C) :
    Mark R ((B ∩ sat R C) ∪ (A \ sat R C)) := by
  refine ⟨(b.cl.inter (sat_cl t c)).union (a.cl.diff (sat_cl t c)),?_,?_⟩
  · rintro x (hx|hx) y (hy|hy) r
    · exact b.thin hx.1 hy.1 r
    · exact (hy.2 (sat_move t hx.2 r)).elim
    · exact (hx.2 (sat_move t hy.2 (t.equiv.symm r))).elim
    · exact a.thin hx.1 hy.1 r
  · intro x
    by_cases h : x ∈ sat R C
    · obtain ⟨y,hy,r⟩ := b.hit x
      exact ⟨y,.inl ⟨hy,sat_move t h r⟩,r⟩
    · obtain ⟨y,hy,r⟩ := a.hit x
      exact ⟨y,.inr ⟨hy,fun a => h (sat_move t a (t.equiv.symm r))⟩,r⟩

end Paper9.AF
