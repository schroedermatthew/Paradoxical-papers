import FOne.Base

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset FOne

namespace Weiss

/-- Binary agreement on a pool of names with at most `m` active names at each point. -/
def VaryPick {X : Type*} [MeasurableSpace X] (E : X → X → Prop) (Q m k : ℕ) : Prop :=
  ∀ A : X → Fin Q → Bool → Prop, (∀ i b, MeasurableSet {x | A x i b}) →
    (∀ x, (univ.filter (fun i => ∃ b, A x i b)).card ≤ m) →
  ∃ (B : X → Fin Q → Prop) (c : X → Fin Q → Bool),
    (∀ i, MeasurableSet {x | B x i}) ∧
    (∀ i, Measurable (fun x => c x i)) ∧
    (∀ x i, B x i → A x i (c x i)) ∧
    (∀ x y, E x y → ∀ i, B x i → B y i → c x i = c y i) ∧
    ∀ x, (∑ i, (ind (A x i false) + ind (A x i true))) / 2 ≤
      (∑ i, ind (B x i)) + (m : ℝ) / k

end Weiss
