import FOne.Word
import Weiss.Walk

/-! # The two finite-row interfaces

Slot numbers start at zero, so the slope attached to slot i is the
increment from i to i+1. A column may use any Borel center map with
displacement in a fixed finite set. -/
set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset
namespace Weiss

open FOne
variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

/-- Deterministic columns leaving at most H eligible slots at each site,
independently of the number Q of slots requested. The centers can depend on Q. -/
def FixedRows (S : Finset G) (X : Type*) [MulAction G X] [MeasurableSpace X]
    (C H : ℕ) : Prop :=
  ∀ Q : ℕ, ∃ (D : Finset G) (z : ℕ → Fin C → X → X) (ok : X → ℕ → Prop),
    (∀ j c, Measurable (z j c)) ∧
    (∀ j c x, Adj D x (z j c x)) ∧
    (∀ j, MeasurableSet {x | ok x j}) ∧
    (∀ x, ((range Q).filter (ok x)).card ≤ H) ∧
    ∀ x j, j < Q → ¬ ok x j → ∃ c, ∀ y, Adj S x y → z j c x = z j c y

/-- A row ready for synchronization. Its mesh is controlled by D and
its numerical threshold by K. A slope below one guarantees padding. -/
structure Row (S : Finset G) (X : Type*) [MulAction G X] [MeasurableSpace X]
    (C n K Q : ℕ) where
  D : Finset G
  z : ℕ → Fin C → X → X
  F : X → ℕ → ℝ
  meas : ∀ j c, Measurable (z j c)
  disp : ∀ j c x, Adj D x (z j c x)
  borel : ∀ j, Measurable (fun x => F x j)
  zero : ∀ x, F x 0 = 0
  bounds : ∀ x j, 0 ≤ F x j ∧ F x j ≤ (K : ℝ)
  incr : ∀ x j, 0 ≤ F x (j+1) - F x j ∧ F x (j+1) - F x j ≤ 1
  space : ∀ x y, Adj S x y → ∀ j, |F x j - F y j| ≤ 1 / (2 ^ (n + 6) : ℝ)
  pad : ∀ x j, j < Q → F x (j+1) - F x j < 1 →
      ∃ c, ∀ y, Adj S x y → z j c x = z j c y

/-- The order of the quantifiers allows the length of a row to depend
on the threshold of the following row. -/
def RowSupply (G X : Type*) [Group G] [MulAction G X] [MeasurableSpace X]
    (C : ℕ) : Prop :=
  ∀ (n : ℕ) (S : Finset G), SymmMoves S →
    ∃ K : ℕ, ∀ Q : ℕ, Nonempty (Row S X C n K Q)

end Weiss
