import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Paper5.ColorGood

/-!
# Residual cuts for the flow repair in §14.2

The entry `f x s` means the flow from `x` to `x * s`. For a finite set
with no free outward pair, all boundary entries away from the holes
equal the capacity. Applying the same argument to the negative flow
handles a finite set with no free inward pair.
-/

noncomputable section
namespace Paper5.Cayley

open Set Relation
open scoped Classical

variable {Γ : Type*} [Group Γ] (S : Finset Γ) (C : ℤ)

def Valid (f : Γ → Γ → ℤ) : Prop :=
  ∀ x, ∀ s ∈ S, |f x s| ≤ C ∧ f (x * s) s⁻¹ = -f x s

def divAt (f : Γ → Γ → ℤ) (x : Γ) := ∑ s ∈ S, f x s

def defect (k : ℤ) (f : Γ → Γ → ℤ) (x : Γ) := k - divAt S f x

def FreeStep (P : Set Γ) (f : Γ → Γ → ℤ) (x y : Γ) : Prop :=
  x ∉ P ∧ y ∉ P ∧ ∃ s ∈ S, x * s = y ∧ f x s < C

abbrev FreePath (P : Set Γ) (f : Γ → Γ → ℤ) := ReflTransGen (FreeStep S C P f)

abbrev Connected := EqvGen (fun x y : Γ => ∃ s ∈ S, x * s = y)

/-- The part of the component of `v` outside the holes. -/
def outside (P : Set Γ) (v : Γ) := {x | Connected S v x ∧ x ∉ P}

/-- Condition (34). Each crossing is indexed by its initial vertex and
right generator. -/
def Crosses (P : Set Γ) (f : Γ → Γ → ℤ) : Prop :=
  ∀ v : Γ, ∀ U : Set Γ, U ⊆ outside S P v → U.Infinite →
    (outside S P v \ U).Infinite →
      {e : Γ × Γ | e.1 ∈ U ∧ e.2 ∈ S ∧ e.1 * e.2 ∈ outside S P v \ U ∧
        f e.1 e.2 < C}.Infinite

variable {S C} {f : Γ → Γ → ℤ} {P : Set Γ}

theorem Valid.neg (hf : Valid S C f) : Valid S C (-f) := by
  intro x s hs
  obtain ⟨h, h'⟩ := hf x s hs
  simpa only [Pi.neg_apply, abs_neg, h'] using
    (show |f x s| ≤ C ∧ - -f x s = - -f x s from ⟨h, rfl⟩)

/-- Cancellation of the internal directed edges. -/
theorem sum_div (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hf : Valid S C f) (U : Finset Γ) :
    ∑ x ∈ U, divAt S f x = ∑ e ∈ arcs S U (U : Set Γ)ᶜ, f e.1 e.2 := by
  have internal : (∑ e ∈ arcs S U U, f e.1 e.2) = 0 := by
    have h : (∑ e ∈ arcs S U U, f e.1 e.2) = ∑ e ∈ arcs S U U, -f e.1 e.2 := by
      refine Finset.sum_nbij' flip flip (fun _ he => flip_mem hsym he)
        (fun _ he => flip_mem hsym he) (fun _ _ => flip_flip _) (fun _ _ => flip_flip _) ?_
      rintro ⟨x, s⟩ he
      change f x s = -f (x * s) s⁻¹
      rw [(hf x s ((mem_arcs _ _ _ _ _).mp he).1.2).2, neg_neg]
    rw [Finset.sum_neg_distrib] at h
    omega
  have split (P : Set Γ) : ∑ x ∈ U, divAt S f x =
      (∑ e ∈ arcs S U P, f e.1 e.2) + ∑ e ∈ arcs S U Pᶜ, f e.1 e.2 := by
    unfold divAt arcs
    rw [← Finset.sum_product', ← Finset.sum_filter_add_sum_filter_not
      (U ×ˢ S) (fun e => e.1 * e.2 ∈ P)]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext e
    simp
  rw [split U, internal, zero_add]

/-- Reversing a step changes the sign of the flow on that edge. -/
theorem neg_step (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (hf : Valid S C f)
    {x y : Γ} (h : FreeStep S C P (-f) x y) : FreeStep S C P f y x := by
  obtain ⟨hx, hy, s, hs, rfl, hlt⟩ := h
  refine ⟨hy, hx, s⁻¹, hsym s hs, mul_inv_cancel_right _ _, ?_⟩
  rw [(hf x s hs).2]
  exact hlt

end Paper5.Cayley
