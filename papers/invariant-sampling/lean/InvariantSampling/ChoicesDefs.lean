import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! Invariant choices §1–2. We use zero-based time n, so the printed
forbidden fraction is 1 / 2^(n+1). Every finite alphabet is coded by Fin.
Hyperfiniteness is stated directly for the orbit relation. -/

namespace InvariantSampling.Choices

open Finset

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

/-- The orbit of x includes y, allowing all stabilizers. -/
def SameOrbit (G : Type*) [Group G] [MulAction G X] (x y : X) : Prop :=
  ∃ g : G, g • x = y

/-- An equivalence relation Borel as a subset of the product. -/
structure BorelEq (X : Type*) [MeasurableSpace X] where
  rel : X → X → Prop
  equiv : Equivalence rel
  borel : Measurable (fun z : X × X => rel z.1 z.2)

/-- Increasing finite Borel equivalence relations with union exactly orbit equivalence. -/
def Hyperfinite (G X : Type*) [Group G] [MulAction G X] [MeasurableSpace X] : Prop :=
  ∃ F : ℕ → BorelEq X, (∀ n x, {y | (F n).rel x y}.Finite) ∧
    (∀ n x y, (F n).rel x y → (F (n+1)).rel x y) ∧
    (∀ x y, SameOrbit G x y ↔ ∃ n, (F n).rel x y)

/-- Equality of all digits after a pair-dependent cutoff. -/
def Coherent (G : Type*) [Group G] [MulAction G X] {d : ℕ → ℕ}
    (s : ∀ n, X → Fin (d n)) : Prop :=
  ∀ x y, SameOrbit G x y → ∃ N, ∀ n ≥ N, s n x = s n y

/-- A fixed witness point in each orbit succeeds at arbitrarily late stages. -/
def Success (G : Type*) [Group G] [MulAction G X] {d : ℕ → ℕ}
    (W : ∀ n, X → Finset (Fin (d n))) (s : ∀ n, X → Fin (d n)) : Prop :=
  ∀ y, ∃ x, SameOrbit G x y ∧ ∀ N : ℕ, ∃ n ≥ N, s n x ∉ W n x

/-- Every Borel list problem has a Borel coherent answer succeeding on each class. -/
def Solvable (G X : Type*) [Group G] [MulAction G X] [MeasurableSpace X] : Prop :=
  ∀ (d : ℕ → ℕ), (∀ n, 0 < d n) →
    ∀ (W : ∀ n, X → Finset (Fin (d n))),
    (∀ n a, Measurable fun x => a ∈ W n x) →
    (∀ n x, 2^(n+1) * (W n x).card ≤ d n) →
    ∃ s : ∀ n, X → Fin (d n), (∀ n, Measurable (s n)) ∧
      Coherent G s ∧ Success G W s

end InvariantSampling.Choices
