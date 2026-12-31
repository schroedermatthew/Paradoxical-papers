import Paper9.GermOpen
import Mathlib.Topology.InductiveDimension.Classes

/-! Saturated clopen neighborhoods, and the finiteness argument
for gluing changes of coordinates. -/

open Set Filter Topology TopologicalSpace
noncomputable section
namespace Paper9.Germ

variable {X : Type} [TopologicalSpace X] {E : Tame X} {s u : Set X}


theorem slice_finite (E : Tame X) (s : Set X) (x : X) : (slice E s x).Finite :=
  (E.fin x).subset fun _ h => h.2

variable [T2Space X] [LocallyCompactSpace X] [E.Proper]

theorem homeo_of_move {f : X → X} (hf : Continuous f) (inj : Function.Injective f)
    (move : ∀ x, E.r x (f x)) : ∃ a : H X, ∀ x, a x = f x := by
  have surj : Function.Surjective f := by
    intro x
    have hm : MapsTo f {z | E.r x z} {z | E.r x z} := fun z hz => E.eqv.trans hz (move _)
    obtain ⟨z,_,e⟩ := ((E.fin x).injOn_iff_bijOn_of_mapsTo hm |>.mp inj.injOn).2.2 (E.eqv.refl x)
    exact ⟨z,e⟩
  exact ⟨(Equiv.ofBijective f ⟨inj,surj⟩).toHomeomorphOfContinuousClosed hf (closed_move hf move),fun _ => rfl⟩

omit [T2Space X] [LocallyCompactSpace X] [E.Proper] in
theorem supported {a : H X} (ha : ∀ x ∉ s, a x = x) {x : X} (hx : x ∈ s) : a x ∈ s := by
  by_contra h
  exact h ((a.injective (ha _ h)).symm ▸ hx)

variable [ZeroDimensionalSpace X]

theorem shrink (hs : IsClopen s) {x : X} (hx : x ∈ s)
    (hu : IsOpen u) (hc : slice E s x ⊆ u) :
    ∃ v : Set X, IsClopen v ∧ v ⊆ s ∧ Sat E s v ∧ x ∈ v ∧ v ⊆ u := by
  obtain ⟨w,_,hw,sw,wu⟩ := compact_clopen_between
    (slice_finite E s x).isCompact hu hc
  refine ⟨s \ saturation E (s \ w),hs.diff (clopen_sat E (hs.diff hw)),
    sdiff_subset,?_,⟨hx,?_⟩,?_⟩
  · rintro a ⟨_,ha⟩ b hb r
    exact ⟨hb,fun ⟨c,hc',r'⟩ => ha ⟨c,hc',E.eqv.trans r r'⟩⟩
  · exact fun ⟨z,hz,r⟩ => hz.2 (sw ⟨hz.1,r⟩)
  · rintro z ⟨hz,h⟩
    exact wu (by by_contra hn; exact h ⟨z,⟨hz,hn⟩,E.eqv.refl z⟩)

end Paper9.Germ
