import Weiss.Vary.Cost

/-! # Necessary conditions at a putative unsuccessful minimum

Only live names need normalized rows. Inactive names have zero kernel,
so stationarity and the second variation still range over the full pool. -/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset Real
open FOne (ind Vec rate tol Skew Cell jump tangent acceleration)

namespace Weiss.Vary

variable {V : Type*} {n m L : ℕ} {P : ℝ}

def law (P : ℝ) (N : V → Finset V) (A : V → Chart m L) (u r : V → Vec L) (a : V → V → Vec L)
    (w : V → ℝ) (x y : V) (i : Fin L) : ℝ :=
  w x * kernel P N A u r a x y i

variable [Fintype V]

def dRow (n : ℕ) (A : V → Chart m L) (u : V → Vec L) (w : V → ℝ)
    (Q : V → V → Vec L) (j : Fin L) (f : V → ℝ) (l : V → V → Vec L) (x : V) : ℝ :=
  w x * slope n (A x) (u x) j * f x + ∑ y, ∑ i, Q x y i * tangent u j f l x y i

def ddRow (n : ℕ) (P : ℝ) (A : V → Chart m L) (u : V → Vec L) (w : V → ℝ)
    (Q : V → V → Vec L) (j : Fin L) (f : V → ℝ) (l : V → V → Vec L) (x : V) : ℝ :=
  w x * curve n (A x) (u x) j * f x ^ 2 + ∑ y, ∑ i, Q x y i * acceleration P u j f l x y i

/-- The obstruction that would occur at an unsuccessful minimum. Weights
may vanish on whole components. -/
structure Critical (n : ℕ) (P : ℝ) (N : V → Finset V) (ext : V → Vec L)
    (bd : V → Prop) (A : V → Chart m L) (u r : V → Vec L) (a : V → V → Vec L)
    (w : V → ℝ) : Prop where
  cell : Cell P N ext bd
  skew : Skew a
  box : ∀ x i, |u x i| ≤ 4
  nn : ∀ x, 0 ≤ w x
  high : ∀ x, 0 < w x → (m : ℝ) / (8 * P) ≤ cost n P N ext A u r a x
  bound : ∀ x, cost n P N ext A u r a x ≤ 2 * P * m
  small : (∑ x, w x * ind (bd x)) * 4 < tol P * (∑ x, w x)
  row : ∀ x, 0 < w x → ∀ i ∈ (A x).live, ext x i * exp (-(rate P * r x i)) +
    (∑ y, kernel P N A u r a x y i) = 1
  sym : ∀ x y i, law P N A u r a w x y i = law P N A u r a w y x i
  grad : ∀ x, ¬bd x → ∀ i, w x * slope n (A x) (u x) i +
    (∑ y, law P N A u r a w x y i * (2 * jump u x y i)) = 0
  stable : ∀ (j : Fin L) (f : V → ℝ) (l : V → V → Vec L), (∀ x, bd x → f x = 0) →
    Skew l → (∀ x, dRow n A u w (law P N A u r a w) j f l x = 0) →
    0 ≤ ∑ x, ddRow n P A u w (law P N A u r a w) j f l x

end Weiss.Vary
