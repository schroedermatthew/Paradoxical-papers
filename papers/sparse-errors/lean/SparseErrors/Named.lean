import SparseErrors.Invariant

/-! # The two named statements with the restriction-invariance hypothesis of §1 -/

namespace SparseErrors
open scoped Pointwise Classical
open Filter Topology MeasureTheory

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]
  [Countable G] [StandardBorelSpace X] [MeasurableConstSMul G X]

/-- Theorem A. One transfer handles all the finite source subsets. -/
theorem theoremA {B : ℕ → Finset G} (f : LeftFolner B)
    (A : ℕ → Set X) (h0 : A 0 = Set.univ) (ha : ∀ i, MeasurableSet (A i)) :
    ∃ F : X → X → Prop, Equivalence F ∧ BorelRel F ∧ Hyperfinite F ∧
      (∀ x y, F x y → y ∈ MulAction.orbit G x) ∧
      ∀ i (S : Finset G) (h : ℕ), 0 < h → ∃ L : Finset G, ∃ m,
        BorelTransfer L (A i ∩ errors F S) (A i) h m ∧
        ∀ Y : Finset X, ↑Y ⊆ A i ∩ errors F S → h * Y.card ≤ ((L • Y).filter (· ∈ A i)).card := by
  obtain ⟨F,e,b,v,o,t,_⟩ := theoremsAB f A h0 ha
  exact ⟨F,e,b,v,o,t⟩

/-- Theorem B. Retain Theorem A's conclusions for exactly the same F.
A probability on a restriction is viewed as a measure on X supported there. -/
theorem theoremB {B : ℕ → Finset G} (f : LeftFolner B)
    (A : ℕ → Set X) (h0 : A 0 = Set.univ) (ha : ∀ i, MeasurableSet (A i)) :
    ∃ F : X → X → Prop, Equivalence F ∧ BorelRel F ∧ Hyperfinite F ∧
      (∀ x y, F x y → y ∈ MulAction.orbit G x) ∧
      (∀ i (S : Finset G) (h : ℕ), 0 < h → ∃ L : Finset G, ∃ m,
        BorelTransfer L (A i ∩ errors F S) (A i) h m ∧
        ∀ Y : Finset X, ↑Y ⊆ A i ∩ errors F S → h * Y.card ≤ ((L • Y).filter (· ∈ A i)).card) ∧
      (∀ (S : Finset G) (B : ℕ → Finset G), LeftFolner B →
        Tendsto (fun j => density (errors F S) (B j)) atTop (𝓝 0)) ∧
      ∃ Z : Set X, (∀ x, x ∈ Z ↔ {y | F x y} = MulAction.orbit G x) ∧
        MeasurableSet Z ∧ (∀ (g : G) x, x ∈ Z → g • x ∈ Z) ∧
        (∀ i (ν : Measure X) [IsProbabilityMeasure ν], ν (A i) = 1 →
          InvariantOn G (A i) ν → ν (A i ∩ Z) = 1) ∧
        Hyperfinite (fun x y : Z => y.val ∈ MulAction.orbit G x.val) := by
  obtain ⟨F,e,b,v,o,t,d,Z,a,m,i,p,h⟩ := theoremsAB f A h0 ha
  exact ⟨F,e,b,v,o,t,d,Z,a,m,i,fun j ν _ hν inv => p j ν hν (inv.partial (ha j)),h⟩

end SparseErrors
