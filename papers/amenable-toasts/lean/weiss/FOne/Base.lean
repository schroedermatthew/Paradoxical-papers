/- Changed on 1 January 2027, with a weaker hypothesis. The README of this folder lists the changes. -/
import FOne.PaletteGraph
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Interfaces for Borel dimension growth of actions -/
set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset

namespace FOne
variable {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X]

/-- Right Følner criterion for a discrete group. -/
def Amenable (G : Type*) [Group G] : Prop :=
  ∀ S : Finset G, ∀ k : ℕ, ∃ F : Finset G, F.Nonempty ∧
    ∀ g ∈ S, k * ((F.image (· * g)) \ F).card ≤ F.card

def SymmMoves (S : Finset G) : Prop := 1 ∈ S ∧ ∀ g ∈ S, g⁻¹ ∈ S

def Adj (S : Finset G) (x y : X) : Prop := ∃ g ∈ S, g • x = y

def ind (p : Prop) : ℝ := if p then 1 else 0

/-- Finite lists of Borel center maps. For every finite symmetric set `S` and every `b` there is a
list of Borel maps with displacements in one finite set such that at every point all but the
fraction `1/b` of the maps are constant on the points to which `S` takes it. -/
def Centers (G X : Type*) [Group G] [MeasurableSpace X] [MulAction G X] : Prop :=
  ∀ S : Finset G, SymmMoves S → ∀ b : ℕ,
    ∃ (n : ℕ) (_ : 0 < n) (F : Finset G) (z : X → Fin n → X),
      (∀ i, Measurable (fun x => z x i)) ∧
      (∀ x i, Adj F x (z x i)) ∧
      ∀ x, (b : ℝ) * (∑ i, ind (∃ y, Adj S x y ∧ z x i ≠ z y i)) ≤ n

/-- Finitely many Borel sets with a Borel center map in a fixed
finite displacement set, constant along every internal edge.
Every vertex lies in at least half the sets. -/
def HasMenu (S : Finset G) (X : Type*) [MeasurableSpace X] [MulAction G X] : Prop :=
  ∃ (n : ℕ) (_ : 0 < n) (F : Finset G) (A : X → Fin n → Prop) (z : X → Fin n → X),
    (∀ i, MeasurableSet {x | A x i}) ∧
    (∀ i, Measurable (fun x => z x i)) ∧
    (∀ x i, A x i → Adj F x (z x i)) ∧
    (∀ x y, Adj S x y → ∀ i, A x i → A y i → z x i = z y i) ∧
    ∀ x, (n : ℝ) / 2 ≤ ∑ i, ind (A x i)

/-- A partial agreement rule for binary tests at m positions. -/
def Pick (E : X → X → Prop) (m k : ℕ) : Prop :=
  ∀ A : X → Fin m → Bool → Prop, (∀ i b, MeasurableSet {x | A x i b}) →
  ∃ (B : X → Fin m → Prop) (c : X → Fin m → Bool),
    (∀ i, MeasurableSet {x | B x i}) ∧
    (∀ i, Measurable (fun x => c x i)) ∧
    (∀ x i, B x i → A x i (c x i)) ∧
    (∀ x y, E x y → ∀ i, B x i → B y i → c x i = c y i) ∧
    ∀ x, (∑ i, (ind (A x i false) + ind (A x i true))) / 2 ≤
      (∑ i, ind (B x i)) + (m : ℝ) / k

def HasCover (S : Finset G) (X : Type*) [MeasurableSpace X] [MulAction G X] (m : ℕ) : Prop :=
  ∃ (F : Finset G) (A : X → Fin m → Prop) (z : X → Fin m → X),
    (∀ i, MeasurableSet {x | A x i}) ∧
    (∀ x i, A x i → Adj F x (z x i)) ∧
    (∀ x y, Adj S x y → ∀ i, A x i → A y i → z x i = z y i) ∧
    ∀ x, ∃ i, A x i

def PolyPick (S : Finset G) (X : Type*) [MeasurableSpace X] [MulAction G X]
    (L p : ℕ) : Prop :=
  ∀ m k : ℕ, 1 ≤ k → L * k ^ p ≤ m → Pick (Adj S : X → X → Prop) m k

end FOne
