import Paper9.AFExchange

/-! A prescribed pair of transversals can be made consecutive in
a cyclic order on every fiber. Insert one sparse clopen set at a time. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.AF

variable {X : Type} [TopologicalSpace X] {R : X → X → Prop} {A B C U : Set X}


def Cycle (R : X → X → Prop) (U : Set X) (T : X ≃ₜ X) : Prop :=
  ∀ x, ∀ S : X → X → Prop, Equivalence S →
    (∀ z ∈ U, R x z → S z (T z)) →
    ∀ y ∈ U, ∀ z ∈ U, R x y → R x z → S y z

structure Tour (R : X → X → Prop) (A B U : Set X) (T : X ≃ₜ X) : Prop where
  move : ∀ x, R x (T x)
  out : ∀ x ∉ U, T x = x
  step : ∀ x ∈ A, T x ∈ B
  cycle : Cycle R U T

variable [T2Space X] [CompactSpace X]

theorem two (t : AFTower R) (a : Mark R A) (b : Mark R B) (dis : Disjoint A B) :
    ∃ T, Tour R A B (A ∪ B) T := by
  obtain ⟨T,m,_,_,step,out⟩ := exchange t a b.cl b.thin dis
  refine ⟨T,m,fun x h => out x (fun k => h (.inr k)) (.inl (fun k => h (.inl k))),
    fun x hx => step _ hx (b.hit _),?_⟩
  intro x S eq link
  obtain ⟨v,hv,r⟩ := a.hit x
  have reach (y) (hy : y ∈ A ∪ B) (ry : R x y) : S v y := by
    rcases hy with h|h
    · rw [a.thin h hv (t.equiv.trans (t.equiv.symm ry) r)]; exact eq.refl _
    · have ty := b.thin h (step v hv (b.hit v)) (t.equiv.trans
        (t.equiv.symm ry) (t.equiv.trans r (m v)))
      rw [ty]; exact link _ (.inl hv) r
  exact fun y hy z hz ry rz => eq.trans (eq.symm (reach _ hy ry)) (reach _ hz rz)

theorem add (t : AFTower R) (b : Mark R B) (dis : Disjoint A B)
    (au : A ⊆ U) (bu : B ⊆ U) {T} (h : Tour R A B U T) (c : IsClopen C)
    (tc : Thin R C) (d : Disjoint U C) : ∃ V, Tour R A B (U ∪ C) V := by
  obtain ⟨f,m,i,toB,toC,out⟩ := exchange t b c tc (d.mono_left bu)
  have no (x) (hx : x ∈ U) : x ∉ C := disjoint_left.mp d hx
  have fix (x) (hx : x ∈ C) : T x = x := h.out x (fun hu => no _ hu hx)
  refine ⟨f.trans T,fun x => t.equiv.trans (m x) (h.move _),?_,?_,?_⟩
  · intro x hx
    have hn : x ∉ U := fun a => hx (.inl a)
    rw [Homeomorph.trans_apply,out x (fun k => hx (.inr k)) (.inl (fun a => hn (bu a)))]
    exact h.out x hn
  · intro x hx
    rw [Homeomorph.trans_apply,out _ (no _ (au hx)) (.inl (disjoint_left.mp dis hx))]
    exact h.step _ hx
  · intro x S eq link
    have old : ∀ z ∈ U, R x z → S z (T z) := by
      intro z hz rz
      have h1 : S z (T (f z)) := link z (.inl hz) rz
      by_cases hc : z ∈ B ∧ z ∈ sat R C
      · have hz' := toC z hc.1 hc.2
        rw [fix _ hz'] at h1
        have h2 : S (f z) (T (f (f z))) := link _ (.inr hz') (t.equiv.trans rz (m z))
        rw [i] at h2
        exact eq.trans h1 h2
      · rw [out _ (no _ hz) (not_and_or.mp hc)] at h1
        exact h1
    have reduce (z) (hz : z ∈ U ∪ C) (rz : R x z) : ∃ y ∈ U, R x y ∧ S z y := by
      rcases hz with hz|hz
      · exact ⟨z,hz,rz,eq.refl _⟩
      · have fy := bu (toB _ hz)
        have ry := t.equiv.trans rz (m z)
        have hl : S (f z) (T (f (f z))) := link _ (.inl fy) ry
        rw [i,fix _ hz] at hl
        exact ⟨_,fy,ry,eq.symm hl⟩
    intro y hy z hz ry rz
    obtain ⟨v,hv,rv,sy⟩ := reduce y hy ry
    obtain ⟨w,hw,rw,sz⟩ := reduce z hz rz
    exact eq.trans sy (eq.trans (h.cycle x S eq old _ hv _ hw rv rw) (eq.symm sz))

variable [ZeroDimensionalSpace X]

theorem tour (t : AFTower R) (a : Mark R A) (b : Mark R B) (dis : Disjoint A B)
    (hu : IsClopen U) (au : A ⊆ U) (bu : B ⊆ U) :
    ∃ T, Tour R A B U T := by
  classical
  obtain ⟨D,hd,all⟩ := cover t
  suffices h : ∃ V, IsClopen V ∧ V ⊆ U ∧ A ⊆ V ∧ B ⊆ V ∧
      (∀ W ∈ D, U ∩ W ⊆ V) ∧ ∃ T, Tour R A B V T by
    obtain ⟨V,_,vu,_,_,v,h⟩ := h
    have e : U = V := Subset.antisymm (fun x hx => by
      obtain ⟨W,hw,xw⟩ := all x; exact v W hw ⟨hx,xw⟩) vu
    rwa [e]
  clear all
  induction D using Finset.induction_on with
  | empty => exact ⟨A ∪ B,a.cl.union b.cl,union_subset au bu,subset_union_left,subset_union_right,
      by simp,two t a b dis⟩
  | @insert W D _ ih =>
    obtain ⟨V,hv,vu,av,bv,v,T,h⟩ := ih (fun _ k => hd _ (Finset.mem_insert_of_mem k))
    obtain ⟨hw,tw⟩ := hd _ (Finset.mem_insert_self W D)
    let C := (U ∩ W) \ V
    have hc : Thin R C := fun _ x _ y => tw x.1.2 y.1.2
    have dc : Disjoint V C := disjoint_left.mpr fun _ x y => y.2 x
    refine ⟨V ∪ C,hv.union ((hu.inter hw).diff hv),union_subset vu (fun _ k => k.1.1),
      av.trans subset_union_left,bv.trans subset_union_left,?_,
      add t b dis av bv h ((hu.inter hw).diff hv) hc dc⟩
    intro L hl x hx
    rcases Finset.mem_insert.mp hl with rfl|k
    · by_cases e : x ∈ V
      · exact .inl e
      · exact .inr ⟨hx,e⟩
    · exact .inl (v _ k hx)

end Paper9.AF
