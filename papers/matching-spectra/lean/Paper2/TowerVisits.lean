import Paper2.TowerStage

/-!
Shrink the bases and then run the construction backwards to shrink the
tops. At a given step it suffices to make all orbits visit one prescribed
clopen, since each permanent transition will survive every later step.
-/
noncomputable section

namespace Paper2.Towers
open Relation TopologicalSpace
variable {X Q : Type*} [TopologicalSpace X] {μ : Set X → Q}
namespace Stage

variable (s : Stage μ)

theorem link_back {x y : X} (p : Link s.F s.B x y) :
    Link s.F.symm s.top x y := by
  induction p with
  | rel x y h =>
    rcases h with ⟨hn,rfl⟩
    exact .symm _ _ (.rel _ _ (by simp [top,hn]))
  | refl x => exact .refl x
  | symm x y _ h => exact .symm _ _ h
  | trans x y z _ _ h g => exact .trans _ _ _ h g

def reverse : Stage μ where
  F := s.F.symm
  B := s.top
  cl := s.cl.preimage s.F.continuous
  pres U hu := by
    have hv : IsClopen (s.F.symm '' U) := by
      rw [Homeomorph.image_eq_preimage_symm]
      exact hu.preimage s.F.continuous
    have e := s.pres _ hv
    rw [Set.image_image] at e
    simpa using e.symm
  turn x := s.link_back (.symm _ _ (by simpa [Link] using s.turn (s.F.symm x)))
  reach x := by
    obtain ⟨b,hb,h⟩ := s.reach x
    refine ⟨s.F.symm b,by simpa [top],s.link_back (.trans _ _ _ h (.symm _ _ ?_))⟩
    simpa [Link] using s.turn (s.F.symm b)

@[simp] theorem reverse_top : s.reverse.top = s.B := by
  ext
  simp [reverse,top]

@[simp] theorem reverse_reverse : s.reverse.reverse = s := by
  have e := s.reverse_top
  unfold reverse at *
  cases s
  simp [top] at *
  aesop

theorem Extends.reverse {s t : Stage μ} (h : t.Extends s) : t.reverse.Extends s.reverse := by
  refine ⟨h.top_sub,fun x hx => h.inv_eq x ?_⟩
  simpa [Stage.reverse,top] using hx

def sat (U : Set X) : Set X := {x | ∃ y ∈ U, Link s.F s.B x y}

theorem sat_open {U : Set X} (hu : IsOpen U) : IsOpen (s.sat U) := by
  let V := s.sat U
  have hV : U ⊆ interior V :=
    interior_maximal (fun x hx => ⟨x,hx,.refl x⟩) hu
  have go (x y : X) (h : Link s.F s.B x y) : x ∈ interior V ↔ y ∈ interior V := by
    induction h with
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
    | rel x y h =>
      obtain ⟨_,rfl⟩ := h
      constructor
      · intro hx
        refine interior_maximal (t := s.F '' interior V) ?_ (s.F.isOpenMap _ isOpen_interior)
          (Set.mem_image_of_mem _ hx)
        rintro _ ⟨a,ha,rfl⟩
        obtain ⟨b,hb,hab⟩ := interior_subset ha
        exact ⟨b,hb,.trans _ _ _ (.symm _ _ (s.turn a)) hab⟩
      · intro hx
        refine interior_maximal (t := s.F ⁻¹' interior V) ?_
          (isOpen_interior.preimage s.F.continuous) hx
        intro a ha
        obtain ⟨b,hb,hab⟩ := interior_subset (show s.F a ∈ interior V from ha)
        exact ⟨b,hb,.trans _ _ _ (s.turn a) hab⟩
  rw [← interior_eq_iff_isOpen]
  apply Set.Subset.antisymm interior_subset
  rintro x ⟨y,hy,hxy⟩
  exact (go x y hxy).mpr (hV hy)

end Stage
end Paper2.Towers
