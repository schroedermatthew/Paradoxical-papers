import Mathlib.GroupTheory.CoprodI
import Paper7.LayerGroupBase

/-! # Paper 7, §14.3. Splitting the group by the first letter

Read each generator in its first-letter factor, either as the root
coordinate or as the coordinate given by the remaining nonempty word.
This gives the inverse of the natural map from the free product.
-/

noncomputable section
open Function Monoid
namespace Paper7.Layer.BranchGroup

variable {I C : Type} [CommGroup C]

abbrev Product (I C : Type) [CommGroup C] :=
  CoprodI (fun _ : I => C × BranchGroup I C)

abbrev single (i : I) : C × BranchGroup I C →* Product I C :=
  CoprodI.of (i := i) (M := fun _ : I => C × BranchGroup I C)

private def splitVertex (i : I) : List I → C →* Product I C
  | [] => (single i).comp (MonoidHom.inl C _)
  | j :: w => (single i).comp ((MonoidHom.inr C _).comp (vertex j w))

private theorem split_commutes (i : I) (w v : List I) (h : w <+: v) (a b : C) :
    Commute (splitVertex i w a) (splitVertex i v b) := by
  cases w with
  | nil =>
    cases v with
    | nil => exact (show Commute a b from mul_comm a b).map (splitVertex i [])
    | cons j v => exact (MonoidHom.commute_inl_inr a (vertex j v b)).map (single i)
  | cons j w =>
    cases v with
    | nil => simp at h
    | cons k v =>
      obtain ⟨rfl,h'⟩ := List.cons_prefix_cons.mp h
      exact ((commute j h' a b).map (MonoidHom.inr C _)).map (single i)

/-- Read the first letter of a nonempty word. -/
def split : BranchGroup I C →* Product I C := extend splitVertex split_commutes

@[simp] theorem split_root (i : I) (a : C) :
    split (vertex i [] a) = single i (a,1) := by
  rw [split,extend_vertex]
  rfl

@[simp] theorem split_child (i j : I) (w : List I) (a : C) :
    split (vertex i (j :: w) a) = single i (1,vertex j w a) := by
  rw [split,extend_vertex]
  rfl

@[simp] theorem split_below (i : I) (g : BranchGroup I C) :
    split (below i g) = single i (1,g) := by
  have eq : split.comp (below i) = (single i).comp (MonoidHom.inr C (BranchGroup I C)) := by
    apply hom_ext
    intro j w a
    rw [MonoidHom.comp_apply,below_vertex,split_child]
    rfl
  exact DFunLike.congr_fun eq g

@[simp] theorem split_branch (i : I) (p : C × BranchGroup I C) :
    split (branch i p) = single i p := by
  rcases p with ⟨a,g⟩
  rw [branch_apply,map_mul,split_root,split_below,← map_mul]
  simp

/-- Restore the first letter at every coordinate of the factor. -/
def join : Product I C →* BranchGroup I C :=
  CoprodI.lift (M := fun _ : I => C × BranchGroup I C) branch

@[simp] theorem join_single (i : I) (p : C × BranchGroup I C) :
    join (single i p) = branch i p := CoprodI.lift_of _ _

theorem join_split : (join (I := I) (C := C)).comp split = MonoidHom.id _ := by
  apply hom_ext
  intro i w a
  cases w <;> simp

theorem split_join : (split (I := I) (C := C)).comp join = MonoidHom.id _ := by
  apply CoprodI.ext_hom
  intro i
  apply MonoidHom.ext
  intro p
  change split (join (single i p)) = single i p
  rw [join_single,split_branch]

/-- The first-letter free product decomposition, including its inverse. -/
def equiv (I C : Type) [CommGroup C] : Product I C ≃* BranchGroup I C :=
  MonoidHom.toMulEquiv join split split_join join_split

@[simp] theorem equiv_single (i : I) (p : C × BranchGroup I C) :
    equiv I C (single i p) = branch i p := join_single _ _

theorem branch_injective (i : I) : Injective (branch (C := C) i) := by
  intro x y h
  have e := congrArg split h
  rw [split_branch,split_branch] at e
  exact CoprodI.of_injective (M := fun _ : I => C × BranchGroup I C) i e

theorem below_injective (i : I) : Injective (below (C := C) i) := by
  intro x y h
  rw [← branch_below,← branch_below] at h
  exact congrArg Prod.snd (branch_injective i h)

theorem root_injective (i : I) : Injective (vertex (C := C) i []) := by
  intro x y h
  rw [← branch_root,← branch_root] at h
  exact congrArg Prod.fst (branch_injective i h)

theorem vertex_injective (i : I) (w : List I) : Injective (vertex (C := C) i w) := by
  induction w generalizing i with
  | nil => exact root_injective i
  | cons j w ih =>
    intro a b h
    rw [← below_vertex,← below_vertex] at h
    exact ih j (below_injective i h)

end Paper7.Layer.BranchGroup
