import LampQueries.Adaptive
import Mathlib.Order.PiLex

/-! # §3. The least element and the shape of a spectral set -/
open Finset LampSpeed.Phase
open scoped Classical
noncomputable section
namespace LampQueries

abbrev Sample := {D : Finset W // D.Nonempty}

def sites := (exists_surjective_nat ℤ).choose

/-- Compare heights first, then the lamps in a fixed enumeration. -/
def key (v : W) : Lex (ℕ → ℤ) := toLex fun n =>
  Nat.casesOn n v.height (fun i => v.lamps (sites i))

theorem key_inj : Function.Injective key := by
  intro v w e
  have h : ofLex (key v) = ofLex (key w) := congrArg ofLex e
  refine Lamp.ext (Finsupp.ext ?_) (congrFun h 0)
  intro j
  obtain ⟨i,rfl⟩ := (exists_surjective_nat ℤ).choose_spec j
  exact congrFun h (i+1)

theorem key_lt {v w g : W} (h : g.height = 0) (e : key v < key w) :
    key (g*v) < key (g*w) := by
  have plus (a : W) (i : ℕ) :
      ofLex (key (g*a)) i = ofLex (key g) i + ofLex (key a) i := by
    cases i with
    | zero => rfl
    | succ i =>
      change (g*a).lamps (sites i) = g.lamps _ + a.lamps _
      simp [mul_lamps,h]
  change Pi.Lex (· < ·) (· < ·) (ofLex (key v)) (ofLex (key w)) at e
  obtain ⟨i,a,b⟩ := e
  change Pi.Lex (· < ·) (· < ·) (ofLex (key (g*v))) (ofLex (key (g*w)))
  refine ⟨i,fun j hj => ?_,?_⟩
  · rw [plus,plus,a j hj]
  · rw [plus,plus]
    exact add_lt_add_right b _

def anchor (D : Sample) : W := (D.val.exists_min_image key D.property).choose

theorem anchor_mem (D : Sample) : anchor D ∈ D.val :=
  (D.val.exists_min_image key D.property).choose_spec.1

theorem anchor_le (D : Sample) (x : W) (hx : x ∈ D.val) : key (anchor D) ≤ key x :=
  (D.val.exists_min_image key D.property).choose_spec.2 x hx

def push (g : W) (D : Sample) : Sample :=
  ⟨D.val.image (g*·),D.property.image _⟩

def shape (D : Sample) := D.val.image (fun x => (anchor D)⁻¹*x)

theorem shape_size (D : Sample) : (shape D).card = D.val.card :=
  card_image_of_injective _ (mul_right_injective _)

theorem anchor_push (g : W) (h : g.height = 0) (D : Sample) :
    anchor (push g D) = g*anchor D := by
  apply key_inj
  apply le_antisymm (anchor_le _ _ (mem_image.mpr ⟨_,anchor_mem _,rfl⟩))
  obtain ⟨x,hx,e⟩ := mem_image.mp (anchor_mem (push g D))
  rw [← e]
  rcases (anchor_le D x hx).eq_or_lt with a|a
  · rw [key_inj a]
  · exact (key_lt h a).le

theorem shape_push (g : W) (h : g.height = 0) (D : Sample) :
    shape (push g D) = shape D := by
  unfold shape
  rw [anchor_push g h]
  simp only [push,Finset.image_image,Function.comp_def,mul_inv_rev,mul_assoc,inv_mul_cancel_left]

theorem shape_hits {D : Sample} {J : Finset W} (e : ∃ x ∈ D.val, x ∈ J) :
    ∃ s ∈ shape D, anchor D * s ∈ J := by
  obtain ⟨x,hx,hy⟩ := e
  exact ⟨_,mem_image.mpr ⟨x,hx,rfl⟩,by simpa⟩

end LampQueries
