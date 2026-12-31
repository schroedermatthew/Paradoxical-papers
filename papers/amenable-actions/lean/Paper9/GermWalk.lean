import Paper9.GermDefs

/-! Finitely many global charts generate a tower. On a small
neighborhood of each source, transitions between its finitely many
targets agree identically by uniqueness of the selected germs. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.Germ

variable {X : Type} [TopologicalSpace X] {E : Tame X} {s u : Set X}


def steps (D : Set (H X)) := D ∪ Homeomorph.symm '' D

inductive Walk (D : Set (H X)) (x : X) : X → Prop
  | start : Walk D x x
  | next {f : H X} {y} : Walk D x y → f ∈ steps D → Walk D x (f y)

namespace Walk
variable {D F : Set (H X)} {A : Atlas E univ} {x y z : X}

theorem invstep {f : H X} (h : f ∈ steps D) : f.symm ∈ steps D := by
  rcases h with h|⟨g,h,rfl⟩
  · exact .inr (mem_image_of_mem _ h)
  · exact .inl h

theorem trans (h : Walk D x y) (k : Walk D y z) : Walk D x z := by
  induction k with
  | start => exact h
  | next _ f ih => exact ih.next f

theorem symm (h : Walk D x y) : Walk D y x := by
  induction h with
  | start => exact start
  | @next f z _ h ih =>
    have r : Walk D (f z) z := by
      have w := next (start (x := f z)) (invstep h)
      rwa [f.symm_apply_apply] at w
    exact r.trans ih

theorem equiv (D : Set (H X)) : Equivalence (Walk D) :=
  ⟨fun _ => start,fun h => h.symm,fun h k => h.trans k⟩

theorem mono (le : D ⊆ F) (h : Walk D x y) : Walk F x y := by
  induction h with
  | start => exact start
  | next _ h ih => exact ih.next (union_subset_union le (image_mono le) h)

variable (hd : ∀ f ∈ D, ∀ x, A.has f x)
include hd

theorem chart_step {f : H X} (h : f ∈ steps D) (x : X) : A.has f x := by
  rcases h with h|⟨g,h,rfl⟩
  · exact hd _ h _
  · simpa using A.inv (hd _ h (g.symm x))

theorem chart (h : Walk D x y) : ∃ f : H X, f x = y ∧ ∀ z, A.has f z ∧ Walk D z (f z) := by
  induction h with
  | start => exact ⟨Homeomorph.refl X,rfl,fun _ => ⟨A.refl (mem_univ _),start⟩⟩
  | @next f y _ h ih =>
    obtain ⟨g,e,hg⟩ := ih
    exact ⟨g.trans f, congrArg f e,fun z =>
      ⟨A.comp (hg z).1 (chart_step hd h _),(hg z).2.next h⟩⟩

theorem inside (h : Walk D x y) : E.r x y := by
  obtain ⟨f,rfl,hf⟩ := chart hd h
  exact (A.ends (hf x).1).2.2

theorem around (fin : D.Finite) (x : X) :
    ∃ (K : Set X) (_ : K.Finite) (w : K → H X),
      (∀ k z, A.has (w k) z ∧ Walk D z (w k z)) ∧
      ∀ᶠ z in 𝓝 x, ∀ y, Walk D z y → ∃ k, w k z = y := by
  let K := {y | Walk D x y}
  have fk : K.Finite := (E.fin x).subset fun _ h => inside hd h
  let : Finite K := fk.to_subtype
  let : Finite (steps D) := (fin.union (fin.image Homeomorph.symm)).to_subtype
  choose w e h using fun k : K => chart hd k.2
  have init : ∀ᶠ z in 𝓝 x, ∃ k, w k z = z := by
    let k : K := ⟨x,start⟩
    filter_upwards [A.fixed (h k x).1 (e k)] with z hz using ⟨k,hz⟩
  have step : ∀ᶠ z in 𝓝 x, ∀ k : K, ∀ f : steps D, ∃ j : K, w j z = f.1 (w k z) := by
    refine eventually_all.mpr fun k => eventually_all.mpr fun f => ?_
    let j : K := ⟨f.1 k.1,Walk.next k.2 f.2⟩
    have he := A.unique (h j x).1 (A.comp (h k x).1 (chart_step hd f.2 _))
      (show w j x = f.1 (w k x) by rw [e,e])
    filter_upwards [he] with z hz using ⟨j,hz⟩
  refine ⟨K,fk,w,h,?_⟩
  filter_upwards [init,step] with z hz hs
  intro y hy
  induction hy with
  | start => exact hz
  | next _ h ih =>
    obtain ⟨k,rfl⟩ := ih
    exact hs k ⟨_,h⟩

variable [T2Space X]

theorem tower (fin : D.Finite) : AFTower (Walk D) := by
  refine ⟨equiv D,?_,?_,?_⟩
  · rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    rintro ⟨x,y⟩ hn
    obtain ⟨K,fk,w,h,c⟩ := around hd fin x
    let : Finite K := fk.to_subtype
    have avoid : ∀ᶠ p in 𝓝 (x,y), ∀ k, w k p.1 ≠ p.2 := by
      refine eventually_all.mpr fun k => ?_
      exact (isOpen_ne_fun ((w k).continuous.comp continuous_fst) continuous_snd).mem_nhds
        (show w k x ≠ y from fun e => hn (show Walk D x y by rw [← e]; exact (h k _).2))
    filter_upwards [avoid,continuous_fst.continuousAt.eventually c] with p hp hc
    intro r
    obtain ⟨k,hk⟩ := hc _ r
    exact hp k hk
  · intro x y r
    obtain ⟨f,hf,h⟩ := chart hd r
    exact ⟨f,hf,fun z => (h z).2⟩
  · intro x
    obtain ⟨K,fk,w,h,c⟩ := around hd fin x
    let : Finite K := fk.to_subtype
    have avoid : ∀ᶠ p in 𝓝 (x,x), ∀ k, w k p.1 = p.2 → p.1 = p.2 := by
      refine eventually_all.mpr fun k => ?_
      by_cases e : w k x = x
      · filter_upwards [continuous_fst.continuousAt.eventually (A.fixed (h k x).1 e)]
          with p hp using fun he => hp.symm.trans he
      · filter_upwards [(isOpen_ne_fun ((w k).continuous.comp continuous_fst) continuous_snd).mem_nhds
          (show w k x ≠ x from e)] with p hp using fun he => (hp he).elim
    rw [nhds_prod_eq] at avoid
    obtain ⟨U,hU,V,hV,sub⟩ := mem_prod_iff.mp avoid
    obtain ⟨W,hw,wo,xw⟩ := mem_nhds_iff.mp (inter_mem c (inter_mem hU hV))
    refine ⟨W,wo,xw,?_⟩
    intro a ha b hb r
    obtain ⟨k,hk⟩ := (hw ha).1 b r
    exact sub (show (a,b) ∈ U ×ˢ V from ⟨(hw ha).2.1,(hw hb).2.2⟩) k hk

end Walk
end Paper9.Germ
