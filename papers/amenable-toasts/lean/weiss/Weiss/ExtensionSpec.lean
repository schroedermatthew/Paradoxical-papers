import Weiss.Base
import Weiss.AlphabetSpec
set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset
namespace Weiss

open FOne

/-- A collection of partial center maps. Each occupied column agrees
on adjacent pairs of occupied points, for the full move set T. -/
def PartialRows {G : Type*} [Group G] (T : Finset G) (X : Type*) [MulAction G X]
    [MeasurableSpace X] (Q C m : ℕ) : Prop :=
  ∃ (D : Finset G) (A : Fin Q → Fin C → X → Prop) (z : Fin Q → Fin C → X → X),
    (∀ i c, MeasurableSet {x | A i c x}) ∧
    (∀ i c, Measurable (z i c)) ∧
    (∀ i c x, A i c x → Adj D x (z i c x)) ∧
    (∀ i c x y, Adj T x y → A i c x → A i c y → z i c x = z i c y) ∧
    ∀ x, (univ.filter (fun i => ¬ ∃ c, A i c x)).card ≤ m

end Weiss
