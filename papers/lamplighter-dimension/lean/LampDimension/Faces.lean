import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # §5.1. A finite parity proof of the cube obstruction

We use ordered simplices and count modulo two. The test on a simplex
is obtained from its facets. -/
namespace LampDimension.Cube
open Finset
open scoped Classical
noncomputable section
abbrev K := ZMod 2
variable {α β : Type*}

theorem twice (a : K) : a + a = 0 := by
  rw [← two_mul,show (2 : K) = 0 by decide,zero_mul]

def faces (f : List α → K) : List α → K
  | [] => 0
  | x::xs => f xs + faces (fun ys => f (x::ys)) xs

theorem faces_add (f g : List α → K) (xs : List α) :
    faces (fun ys => f ys + g ys) xs = faces f xs + faces g xs := by
  induction xs generalizing f g with
  | nil => simp [faces]
  | cons x xs ih => rw [faces,faces,faces,ih (fun ys => f (x::ys)) (fun ys => g (x::ys))]; abel

theorem faces_congr (xs : List α) (f g : List α → K)
    (eq : ∀ ys : List α, ys ⊆ xs → f ys = g ys) : faces f xs = faces g xs := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    rw [faces,faces,eq xs (List.subset_cons_of_subset _ (List.Subset.refl _))]
    exact congrArg _ (ih _ _ (fun ys h => eq _ (List.cons_subset_cons x h)))

theorem faces_map (u : α → β) (f : List β → K) (xs : List α) :
    faces (fun ys => f (ys.map u)) xs = faces f (xs.map u) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [faces,List.map_cons,faces]
    exact congrArg _ (ih (fun ys => f (u x :: ys)))

/-- A prism is triangulated by switching from u to v at one vertex. -/
def prism (u v : α → β) : List α → (List β → K) → K
  | [], _ => 0
  | x::xs, f => f (u x :: v x :: xs.map v) + prism u v xs (fun ys => f (u x::ys))

theorem prism_add (u v : α → β) (xs : List α) (f g : List β → K) :
    prism u v xs (fun ys => f ys + g ys) = prism u v xs f + prism u v xs g := by
  induction xs generalizing f g with
  | nil => simp [prism]
  | cons x xs ih =>
    rw [prism,prism,prism,ih (fun ys => f (u x::ys)) (fun ys => g (u x::ys))]
    abel

theorem prism_boundary (u v : α → β) (xs : List α) (f : List β → K) :
    prism u v xs (faces f) =
      f (xs.map v) + f (xs.map u) + faces (fun ys => prism u v ys f) xs := by
  induction xs generalizing f with
  | nil => simp [faces,prism,twice]
  | cons x xs ih =>
    let g := fun ys => f (u x::ys)
    have h : (fun ys => faces f (u x::ys)) = fun ys => f ys + faces g ys := rfl
    rw [prism,h,prism_add,ih g,faces,List.map_cons,List.map_cons,faces]
    have a : (fun ys => prism u v (x::ys) f) =
        fun ys => g (v x :: ys.map v) + prism u v ys g := rfl
    rw [faces,a,faces_add,faces_map v (fun ys => g (v x::ys))]
    change (f (v x :: xs.map v) + (g (xs.map v) + faces (fun ys => g (v x :: ys)) (xs.map v))) +
      (prism u v xs f + (g (xs.map v) + g (xs.map u) + faces (fun ys => prism u v ys g) xs)) =
      f (v x :: xs.map v) + g (xs.map u) + (prism u v xs f +
        (faces (fun ys => g (v x :: ys)) (xs.map v) + faces (fun ys => prism u v ys g) xs))
    have cancel (a b c d e f : K) : a+(b+c)+(d+(b+e+f)) = a+e+(d+(c+f)) := by
      rw [show a+(b+c)+(d+(b+e+f)) = (a+e+(d+(c+f)))+(b+b) by abel,twice,add_zero]
    exact cancel ..

end
end LampDimension.Cube
