import FOne.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp

/-! # Costs for the finite cell argument -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Real

namespace FOne

/-- Scale hypotheses.  P is chosen polynomial in the bit length of the move
set and the desired accuracy.  The parameter n counts the cosine modes. -/
structure Scale (n m : ℕ) (P : ℝ) : Prop where
  large : 1000000 ≤ P
  modes : (n : ℝ)^3 ≤ P
  size : P^160 ≤ (m : ℝ)

variable {n m : ℕ} {P : ℝ}

theorem Scale.pos (h : Scale n m P) : 0 < P := by linarith [h.large]
theorem Scale.one (h : Scale n m P) : 1 ≤ P := by linarith [h.large]
theorem Scale.mpos (h : Scale n m P) : 0 < (m : ℝ) :=
  lt_of_lt_of_le (pow_pos h.pos _) h.size

abbrev Tests (m : ℕ) := Fin m → Bool → Prop
abbrev Vec (m : ℕ) := Fin m → ℝ

def moment (A : Tests m) (u : Vec m) (b : Bool) (j : ℕ) : ℝ :=
  ∑ i, ind (A i b) * cos ((j : ℝ) * u i)

/-- m times the sum of squared normalized Fourier coefficients. -/
def heat (n : ℕ) (A : Tests m) (u : Vec m) : ℝ :=
  ∑ b : Bool, ∑ j ∈ range n, moment A u b (j+1) ^ 2 / m

def slope (n : ℕ) (A : Tests m) (u : Vec m) (i : Fin m) : ℝ :=
  ∑ b : Bool, ∑ j ∈ range n,
    2 * moment A u b (j+1) *
      (-(ind (A i b) * ((j : ℝ)+1) * sin (((j : ℝ)+1) * u i))) / m

def curve (n : ℕ) (A : Tests m) (u : Vec m) (i : Fin m) : ℝ :=
  ∑ b : Bool, ∑ j ∈ range n,
    (2 * (ind (A i b) * ((j : ℝ)+1) * sin (((j : ℝ)+1) * u i))^2 -
     2 * moment A u b (j+1) * ind (A i b) * ((j : ℝ)+1)^2 * cos (((j : ℝ)+1) * u i)) / m

def rate (P : ℝ) : ℝ := P ^ 8
def tol (P : ℝ) : ℝ := 1 / P ^ 44
def trigger (P : ℝ) (m : ℕ) : ℝ := (m : ℝ) / (4 * P)
def levy (b : ℕ) (bd : Prop) : ℝ := 1 - b * ind bd

variable {V : Type*}

def Skew (a : V → V → Vec m) : Prop := ∀ x y i, a x y i = -a y x i

def kernel (P : ℝ) (N : V → Finset V) (u r : V → Vec m) (a : V → V → Vec m)
    (x y : V) (i : Fin m) : ℝ :=
  if y ∈ N x then exp (rate P * ((u x i - u y i)^2 + a x y i - r x i)) else 0

/-- Exterior values of the exponential sums are held fixed at boundary
vertices. With ext zero this is also the cost on the whole action. -/
def bill (P : ℝ) (N : V → Finset V) (ext : V → Vec m)
    (u r : V → Vec m) (a : V → V → Vec m) (x : V) (i : Fin m) : ℝ :=
  r x i + (ext x i * exp (-(rate P * r x i)) +
     ∑ y ∈ N x, exp (rate P * ((u x i - u y i)^2 + a x y i - r x i))) / rate P

def cost (n : ℕ) (P : ℝ) (N : V → Finset V) (ext : V → Vec m) (A : V → Tests m)
    (u r : V → Vec m) (a : V → V → Vec m) (x : V) : ℝ :=
  heat n (A x) (u x) + ∑ i, bill P N ext u r a x i

structure Cell (P : ℝ) (N : V → Finset V) (ext : V → Vec m) (bd : V → Prop) : Prop where
  refl : ∀ x, x ∈ N x
  symm : ∀ x y, y ∈ N x → x ∈ N y
  degree : ∀ x, ((N x).card : ℝ) ≤ exp P
  nonneg : ∀ x i, 0 ≤ ext x i
  inside : ∀ x, ¬bd x → ∀ i, ext x i = 0

/-- One finite step with prescribed boundary allowance.
The universe parameter concerns the finite index set only. -/
def CellStep.{v} (n m : ℕ) (P : ℝ) (b : ℕ) : Prop :=
  ∀ {V : Type v} [Fintype V] (N : V → Finset V) (ext : V → Vec m)
    (bd : V → Prop) (A : V → Tests m) (u r : V → Vec m) (a : V → V → Vec m)
    (s : ℝ), Cell P N ext bd → Skew a → (∀ x i, 0 ≤ u x i ∧ u x i ≤ Real.pi) →
    (∀ x, cost n P N ext A u r a x ≤ P * m) →
    0 < s → s * ((b : ℝ) + 1) ≤ (m : ℝ) / (100 * P) →
    ∃ (u' r' : V → Vec m) (a' : V → V → Vec m),
      Skew a' ∧ (∀ x i, 0 ≤ u' x i ∧ u' x i ≤ Real.pi) ∧
      (∀ x, bd x → u' x = u x) ∧
      ∀ x, cost n P N ext A u' r' a' x ≤
        max (cost n P N ext A u r a x) (trigger P m) - s * levy b (bd x) + s / 4

end FOne
