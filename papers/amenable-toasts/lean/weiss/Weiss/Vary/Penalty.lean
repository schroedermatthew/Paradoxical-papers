import Weiss.Vary.Cost

/-! # Cubic penalty for varying tests -/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset Real
open FOne (Vec levy Skew)

namespace Weiss.Vary

variable {V : Type*} {m L : ℕ}

def excess (n : ℕ) (P : ℝ) (N : V → Finset V) (ext : V → Vec L) (bd : V → Prop)
    (A : V → Chart m L) (b : ℕ) (d : V → ℝ)
    (t : ℝ) (u r : V → Vec L) (a : V → V → Vec L) (x : V) : ℝ :=
  cost n P N ext A u r a x - d x + t * levy b (bd x)

def weight (n : ℕ) (P : ℝ) (N : V → Finset V) (ext : V → Vec L) (bd : V → Prop)
    (A : V → Chart m L) (b : ℕ) (d : V → ℝ)
    (t : ℝ) (u r : V → Vec L) (a : V → V → Vec L) (x : V) : ℝ :=
  3 * (max (excess n P N ext bd A b d t u r a x) 0)^2

variable [Fintype V]

def penalty (n : ℕ) (P : ℝ) (N : V → Finset V) (ext : V → Vec L) (bd : V → Prop)
    (A : V → Chart m L) (b : ℕ) (d : V → ℝ) (s : ℝ)
    (t : ℝ) (u r : V → Vec L) (a : V → V → Vec L) : ℝ :=
  (∑ x, (max (excess n P N ext bd A b d t u r a x) 0)^3) - (s^2 / 64) * t

structure Optimal (n : ℕ) (P : ℝ) (N : V → Finset V) (ext : V → Vec L) (bd : V → Prop)
    (A : V → Chart m L) (b : ℕ) (d : V → ℝ) (s : ℝ)
    (t : ℝ) (u r : V → Vec L) (a : V → V → Vec L) : Prop where
  time : t ∈ Set.Icc 0 s
  skew : Skew a
  min : ∀ (t' : ℝ) (u' r' : V → Vec L) (a' : V → V → Vec L),
    t' ∈ Set.Icc 0 s → (∀ x, bd x → u' x = u x) → Skew a' →
    penalty n P N ext bd A b d s t u r a ≤ penalty n P N ext bd A b d s t' u' r' a'

end Weiss.Vary
