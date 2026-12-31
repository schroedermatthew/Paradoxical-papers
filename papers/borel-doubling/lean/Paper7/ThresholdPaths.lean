import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.SuccPred.Nat
import Mathlib.Tactic.Ring
import Paper7.ThresholdTree

/-!
# Paper 7 §3.2. Signed traversals through a star

A walk is given by its starting vertex and a list of successive colors
and vertices. Backtracking is allowed. At a fixed center each step
contributes its arrival indicator minus its departure indicator. Thus the
incoming score is in the direction of an arrow, and the outgoing score
is in the reverse direction before the final negation.
-/

open Classical

namespace Paper7.Threshold
noncomputable section

variable {V C : Type*} {k R : ℕ}

namespace Walk

/-- Final vertex, also for a walk of length zero. -/
def finish (x : V) : List (C × V) → V
  | [] => x
  | (_,y)::p => finish y p

/-- For a walk to be counted, each traversal at z uses a color at z. -/
def Covered (S : Finset C) (z x : V) : List (C × V) → Prop
  | [] => True
  | (c,y)::p => ((x = z ∨ y = z) → c ∈ S) ∧ Covered S z y p

def flag (z x : V) : ℤ := if x = z then 1 else 0

/-- Signed arrivals at z along one color, before orienting by the arrow. -/
def net (z x : V) : List (C × V) → C → ℤ
  | [], _ => 0
  | (c,y)::p, i => (if c = i then flag z y - flag z x else 0) + net z y p i

/-- Cancellation through the interior of the walk. -/
theorem sum_net {S : Finset C} {z x : V} {p : List (C × V)} (h : Covered S z x p) :
    (∑ i ∈ S, net z x p i) = flag z (finish x p) - flag z x := by
  induction p generalizing x with
  | nil => simp [net, finish]
  | cons a p ih =>
    rcases a with ⟨c,y⟩
    obtain ⟨hc,hp⟩ := h
    simp only [net, finish, Finset.sum_add_distrib, ih hp, Finset.sum_ite_eq]
    by_cases ce : c ∈ S
    · rw [ite_eq_left ce]
      ring
    · have hx : x ≠ z := fun e => ce (hc (.inl e))
      have hy : y ≠ z := fun e => ce (hc (.inr e))
      simp [flag, ce, hx, hy]

end Walk

/-- Local data from a physical tree. The input set can be any finite window
containing the center starts and the paths needed for the score. The global
injectivity field can be supplied by Paper7.injective_over on rooted types.
The radius field only needs an upper height bound from the starting point. -/
structure Window (V C : Type*) (k R : ℕ) (I O : Finset C) where
  z : V
  h : V → ℤ
  F : V × Fin (k+1) → V × Fin k
  injective : Function.Injective F
  starts : Finset (V × Fin (k+1))
  allStarts : ∀ i, (z,i) ∈ starts
  radius : ∀ i, h (F (z,i)).1 ≤ h z + R
  path : V × Fin (k+1) → List (C × V)
  cover : ∀ p ∈ starts, Walk.Covered (I ∪ O) z p.1 (path p)
  endpoint : ∀ p ∈ starts, Walk.finish p.1 (path p) = (F p).1

namespace Window

variable {I O : Finset C} (A : Window V C k R I O)

def kept (t : ℤ) := A.starts.filter fun p => A.h (A.F p).1 ≤ A.h A.z + t

def ends (t : ℤ) := (A.kept t).filter fun p => (A.F p).1 = A.z

def begins (t : ℤ) := (A.kept t).filter fun p => p.1 = A.z

theorem ends_le (t : ℤ) : (A.ends t).card ≤ k := by
  have h : (A.ends t).card ≤ (Finset.univ : Finset (Fin k)).card := by
    apply Finset.card_le_card_of_injOn (fun p => (A.F p).2)
    · intro p _
      exact Finset.mem_univ _
    · intro p hp q hq he
      have hp' : (A.F p).1 = A.z := (Finset.mem_filter.mp hp).2
      have hq' : (A.F q).1 = A.z := (Finset.mem_filter.mp hq).2
      exact A.injective (Prod.ext (hp'.trans hq'.symm) he)
  simpa using h

theorem begins_ge {t : ℤ} (ht : (R:ℤ) ≤ t) : k+1 ≤ (A.begins t).card := by
  have h : (Finset.univ : Finset (Fin (k+1))).card ≤ (A.begins t).card := by
    apply Finset.card_le_card_of_injOn (fun i => (A.z,i))
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨A.allStarts i, (A.radius i).trans (add_le_add_right ht _)⟩, rfl⟩
    · intro i _ j _ he
      exact congrArg Prod.snd he
  simpa using h

def net (t : ℤ) (c : C) :=
  ∑ p ∈ A.kept t, Walk.net A.z p.1 (A.path p) c

def incoming (t : ℤ) (c : C) := A.net t c

/-- At an outgoing arrow its head has height h(z)+1. -/
def outgoing (q : ℤ) (c : C) := -A.net (q+1) c

/-- Equation (3), including the shift of the outgoing argument. -/
theorem balance (t : ℤ) (hd : Disjoint I O) :
    (∑ i ∈ I, A.incoming t i) - (∑ j ∈ O, A.outgoing (t-1) j) =
    ((A.ends t).card : ℤ) - (A.begins t).card := by
  simp only [incoming, outgoing, sub_add_cancel, Finset.sum_neg_distrib, sub_neg_eq_add,
    ← Finset.sum_union hd, net]
  rw [Finset.sum_comm]
  have h : ∀ p ∈ A.kept t, (∑ i ∈ I ∪ O, Walk.net A.z p.1 (A.path p) i) =
      Walk.flag A.z (A.F p).1 - Walk.flag A.z p.1 := by
    intro p hp
    have hm := (Finset.mem_filter.mp hp).1
    rw [Walk.sum_net (A.cover p hm), A.endpoint p hm]
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib]
  simp [Walk.flag, ends, begins]

theorem cutoff_bound (t : ℤ) (hd : Disjoint I O) :
    (∑ i ∈ I, A.incoming t i) - (∑ j ∈ O, A.outgoing (t-1) j) ≤ cutoff k R t := by
  rw [A.balance t hd, cutoff]
  have ends := A.ends_le t
  split
  · omega
  · have := A.begins_ge (t := t) (by omega)
    omega

end Window
end
end Paper7.Threshold
