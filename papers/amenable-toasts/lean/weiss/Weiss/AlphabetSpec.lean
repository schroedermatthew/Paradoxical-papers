import Weiss.Vary.Spec
set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset
namespace Weiss

open FOne
variable {X : Type*} [MeasurableSpace X]

/-- Arbitrary finite alphabet version of the varying list selection. -/
def ManyPick (E : X → X → Prop) (Q m k : ℕ) : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (A : X → Fin Q → Ω → Prop), (∀ i b, MeasurableSet {x | A x i b}) →
    (∀ x, (univ.filter (fun i => ∃ b, A x i b)).card ≤ m) →
    ∃ (B : X → Fin Q → Prop) (c : X → Fin Q → Ω),
      (∀ i, MeasurableSet {x | B x i}) ∧
      (∀ i b, MeasurableSet {x | c x i = b}) ∧
      (∀ x i, B x i → A x i (c x i)) ∧
      (∀ x y, E x y → ∀ i, B x i → B y i → c x i = c y i) ∧
      ∀ x, (∑ i, ((univ.filter (A x i)).card : ℝ) / (Fintype.card Ω : ℝ)) ≤
        (∑ i, ind (B x i)) + (m : ℝ) / k

/-- For fixed accuracy the required support size is a constant times
a fixed power of the bit length of the move set. -/
def ManySupply (G X : Type*) [Group G] [MulAction G X] [MeasurableSpace X]
    (e : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ L : ℕ, 1 ≤ L ∧ ∀ (S : Finset G) (d Q m : ℕ), SymmMoves S →
    1 ≤ d → S.card ≤ 2 ^ d → L * d ^ e ≤ m → ManyPick (Adj S : X → X → Prop) Q m k

end Weiss
