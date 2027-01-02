import FOne.Critical
/-! # The cubic penalty on a cell -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Real
namespace FOne

variable {V : Type*} {m : ℕ}

def excess (n : ℕ) (P : ℝ) (N : V → Finset V) (ext : V → Vec m) (bd : V → Prop)
    (A : V → Tests m) (b : ℕ) (d : V → ℝ)
    (t : ℝ) (u r : V → Vec m) (a : V → V → Vec m) (x : V) : ℝ :=
  cost n P N ext A u r a x - d x + t * levy b (bd x)

def weight (n : ℕ) (P : ℝ) (N : V → Finset V) (ext : V → Vec m) (bd : V → Prop)
    (A : V → Tests m) (b : ℕ) (d : V → ℝ)
    (t : ℝ) (u r : V → Vec m) (a : V → V → Vec m) (x : V) : ℝ :=
  3 * (max (excess n P N ext bd A b d t u r a x) 0)^2

variable [Fintype V]

def penalty (n : ℕ) (P : ℝ) (N : V → Finset V) (ext : V → Vec m) (bd : V → Prop)
    (A : V → Tests m) (b : ℕ) (d : V → ℝ) (s : ℝ)
    (t : ℝ) (u r : V → Vec m) (a : V → V → Vec m) : ℝ :=
  (∑ x, (max (excess n P N ext bd A b d t u r a x) 0)^3) - (s^2 / 64) * t

structure Optimal (n : ℕ) (P : ℝ) (N : V → Finset V) (ext : V → Vec m) (bd : V → Prop)
    (A : V → Tests m) (b : ℕ) (d : V → ℝ) (s : ℝ)
    (t : ℝ) (u r : V → Vec m) (a : V → V → Vec m) : Prop where
  time : t ∈ Set.Icc 0 s
  skew : Skew a
  min : ∀ (t' : ℝ) (u' r' : V → Vec m) (a' : V → V → Vec m),
    t' ∈ Set.Icc 0 s → (∀ x, bd x → u' x = u x) → Skew a' →
    penalty n P N ext bd A b d s t u r a ≤ penalty n P N ext bd A b d s t' u' r' a'

end FOne
