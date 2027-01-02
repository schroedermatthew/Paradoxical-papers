import FOne.Cost

/-! # Necessary conditions on a finite cell -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Real

namespace FOne

variable {V : Type*} {n m : ℕ} {P : ℝ}

def law (P : ℝ) (N : V → Finset V) (u r : V → Vec m) (a : V → V → Vec m)
    (w : V → ℝ) (x y : V) (i : Fin m) : ℝ :=
  w x * kernel P N u r a x y i

def jump (u : V → Vec m) (x y : V) (i : Fin m) : ℝ := 2 * (u x i - u y i)

def tangent (u : V → Vec m) (j : Fin m) (f : V → ℝ) (l : V → V → Vec m)
    (x y : V) (i : Fin m) : ℝ :=
  (if i = j then jump u x y i * (f x - f y) else 0) + l x y i

def acceleration (P : ℝ) (u : V → Vec m) (j : Fin m) (f : V → ℝ) (l : V → V → Vec m)
    (x y : V) (i : Fin m) : ℝ :=
  (if i = j then 2 * (f x - f y)^2 else 0) + rate P * tangent u j f l x y i ^ 2

variable [Fintype V]

def dRow (n : ℕ) (A : V → Tests m) (u : V → Vec m) (w : V → ℝ)
    (Q : V → V → Vec m) (j : Fin m) (f : V → ℝ) (l : V → V → Vec m) (x : V) : ℝ :=
  w x * slope n (A x) (u x) j * f x + ∑ y, ∑ i, Q x y i * tangent u j f l x y i

def ddRow (n : ℕ) (P : ℝ) (A : V → Tests m) (u : V → Vec m) (w : V → ℝ)
    (Q : V → V → Vec m) (j : Fin m) (f : V → ℝ) (l : V → V → Vec m) (x : V) : ℝ :=
  w x * curve n (A x) (u x) j * f x ^ 2 + ∑ y, ∑ i, Q x y i * acceleration P u j f l x y i

/-- The obstruction that would occur at an unsuccessful minimum. Weights
may vanish on whole components. -/
structure Critical (n : ℕ) (P : ℝ) (N : V → Finset V) (ext : V → Vec m)
    (bd : V → Prop) (A : V → Tests m) (u r : V → Vec m) (a : V → V → Vec m)
    (w : V → ℝ) : Prop where
  cell : Cell P N ext bd
  skew : Skew a
  box : ∀ x i, |u x i| ≤ 4
  nn : ∀ x, 0 ≤ w x
  high : ∀ x, 0 < w x → (m : ℝ) / (8 * P) ≤ cost n P N ext A u r a x
  bound : ∀ x, cost n P N ext A u r a x ≤ 2 * P * m
  small : (∑ x, w x * ind (bd x)) * 4 < tol P * (∑ x, w x)
  row : ∀ x, 0 < w x → ∀ i, ext x i * exp (-(rate P * r x i)) +
    (∑ y, kernel P N u r a x y i) = 1
  sym : ∀ x y i, law P N u r a w x y i = law P N u r a w y x i
  grad : ∀ x, ¬bd x → ∀ i, w x * slope n (A x) (u x) i +
    (∑ y, law P N u r a w x y i * (2 * jump u x y i)) = 0
  stable : ∀ (j : Fin m) (f : V → ℝ) (l : V → V → Vec m), (∀ x, bd x → f x = 0) →
    Skew l → (∀ x, dRow n A u w (law P N u r a w) j f l x = 0) →
    0 ≤ ∑ x, ddRow n P A u w (law P N u r a w) j f l x

end FOne
