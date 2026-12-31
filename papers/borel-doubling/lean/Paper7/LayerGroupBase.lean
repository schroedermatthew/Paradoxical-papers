import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.Basic.Countable.Basic
import Mathlib.Logic.Equiv.List
import Mathlib.Data.List.Infix

/-! # Paper 7, §14.3. The group on finite nonempty words

Write a nonempty word as `i :: w`. Give each word a copy of an abelian
group `C`, with commutation along prefixes. For cyclic `C` this presents
the power relation by the multiplication table of the cyclic group.
-/

noncomputable section
open Function Set
namespace Paper7.Layer

private abbrev Letter (I C : Type) := I × List I × C

private def rels (I C : Type) [CommGroup C] : Set (FreeGroup (Letter I C)) :=
  {x | (∃ (i : I) (w : List I) (a b : C),
      x = FreeGroup.of (i,w,a) * FreeGroup.of (i,w,b) * (FreeGroup.of (i,w,a*b))⁻¹) ∨
    ∃ (i : I) (w v : List I) (a b : C), w <+: v ∧
      x = FreeGroup.of (i,w,a) * FreeGroup.of (i,v,b) *
        (FreeGroup.of (i,v,b) * FreeGroup.of (i,w,a))⁻¹}

/-- The prefix presentation of §14.3. -/
def BranchGroup (I C : Type) [CommGroup C] := PresentedGroup (rels I C)

namespace BranchGroup

variable {I C Y : Type} [CommGroup C] [Group Y]

instance : Group (BranchGroup I C) :=
  inferInstanceAs (Group (PresentedGroup (rels I C)))

instance [Countable I] [Countable C] : Countable (BranchGroup I C) := by
  let : Countable (FreeGroup (Letter I C)) := inferInstanceAs (Countable (Quot _))
  exact (PresentedGroup.mk_surjective (rels I C)).countable

private def letter (i : I) (w : List I) (a : C) : BranchGroup I C :=
  PresentedGroup.of (rels := rels I C) (i,w,a)

private theorem letter_mul (i : I) (w : List I) (a b : C) :
    letter i w (a*b) = letter i w a * letter i w b := by
  have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := rels I C)
    (x := FreeGroup.of (i,w,a) * FreeGroup.of (i,w,b)) (y := FreeGroup.of (i,w,a*b))
    (Or.inl ⟨i,w,a,b,rfl⟩)
  rw [map_mul] at h
  exact h.symm

/-- The coordinate at the nonempty word `i :: w`. -/
def vertex (i : I) (w : List I) : C →* BranchGroup I C where
  toFun := letter i w
  map_mul' := letter_mul i w
  map_one' := by
    apply mul_left_cancel (a := letter i w (1 : C))
    rw [← letter_mul,mul_one,mul_one]

theorem commute (i : I) {w v : List I} (h : w <+: v) (a b : C) :
    Commute (vertex i w a) (vertex i v b) := by
  have e := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := rels I C)
    (x := FreeGroup.of (i,w,a) * FreeGroup.of (i,v,b))
    (y := FreeGroup.of (i,v,b) * FreeGroup.of (i,w,a))
    (Or.inr ⟨i,w,v,a,b,h,rfl⟩)
  rw [map_mul,map_mul] at e
  exact e

/-- A compatible family of coordinates determines a homomorphism. -/
def extend (f : I → List I → C →* Y)
    (comm : ∀ i, ∀ w v : List I, w <+: v → ∀ a b, Commute (f i w a) (f i v b)) :
    BranchGroup I C →* Y :=
  PresentedGroup.toGroup (rels := rels I C) (f := fun t => f t.1 t.2.1 t.2.2) (by
    rintro _ (⟨i,w,a,b,rfl⟩ | ⟨i,w,v,a,b,h,rfl⟩)
    · simp only [map_mul,map_inv,FreeGroup.lift_apply_of]
      exact mul_inv_cancel _
    · simp only [map_mul,map_inv,FreeGroup.lift_apply_of]
      rw [(comm i w v h a b).eq,mul_inv_cancel])

theorem extend_vertex (f : I → List I → C →* Y)
    (comm : ∀ i, ∀ w v : List I, w <+: v → ∀ a b, Commute (f i w a) (f i v b))
    (i : I) (w : List I) (a : C) : extend f comm (vertex i w a) = f i w a :=
  PresentedGroup.toGroup.of _

theorem hom_ext {f g : BranchGroup I C →* Y}
    (h : ∀ i w a, f (vertex i w a) = g (vertex i w a)) : f = g := by
  apply PresentedGroup.ext (rels := rels I C)
  rintro ⟨i,w,a⟩
  exact h i w a

/-- Prepending a letter sends each generator to its strict descendant. -/
def below (i : I) : BranchGroup I C →* BranchGroup I C :=
  extend (fun j w => vertex i (j :: w)) fun _ _ _ h =>
    commute _ (List.cons_prefix_cons.mpr ⟨rfl,h⟩)

@[simp] theorem below_vertex (i j : I) (w : List I) (a : C) :
    below i (vertex j w a) = vertex i (j :: w) a := by
  rw [below,extend_vertex]

theorem root_commutes (i : I) (a : C) (g : BranchGroup I C) :
    Commute (vertex i [] a) (below i g) := by
  let S : Subgroup (BranchGroup I C) :=
    { carrier := {x | Commute (vertex i [] a) (below i x)}
      one_mem' := by rw [Set.mem_ofPred_eq,map_one]; exact .one_right _
      mul_mem' := fun {x y} hx hy => by
        rw [Set.mem_ofPred_eq,map_mul]
        exact Commute.mul_right hx hy
      inv_mem' := fun {x} hx => by
        rw [Set.mem_ofPred_eq,map_inv]
        exact Commute.inv_right hx }
  apply PresentedGroup.generated_by (rels I C) S _ g
  rintro ⟨j,w,b⟩
  change Commute (vertex i [] a) (below i (vertex j w b))
  rw [below_vertex]
  exact commute i List.nil_prefix a b

/-- Multiplication of the root coordinate by the strict-descendant copy. -/
def branch (i : I) : C × BranchGroup I C →* BranchGroup I C :=
  MonoidHom.noncommCoprod (vertex i []) (below i) (root_commutes i)

theorem branch_apply (i : I) (a : C) (g : BranchGroup I C) :
    branch i (a,g) = vertex i [] a * below i g := rfl

@[simp] theorem branch_root (i : I) (a : C) : branch i (a,1) = vertex i [] a := by
  rw [branch_apply,map_one,mul_one]

@[simp] theorem branch_below (i : I) (g : BranchGroup I C) : branch i (1,g) = below i g := by
  rw [branch_apply,map_one,one_mul]

end BranchGroup
end Paper7.Layer
