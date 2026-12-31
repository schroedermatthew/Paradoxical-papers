import SparseErrors.Fixing

/-! # §§1–4. Finite-stage assertion, Theorems A and B -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]


open MeasureTheory

/-- Equation (4). Choose both finite bound sequences before the space, action
and Borel sets. Positive indices carry the transfers. -/
theorem finite_stages {B : ℕ → Finset G} (f : LeftFolner B)
    (T : ℕ → Finset G) (ht : ∀ n, 1 ∈ T n) (inc : Monotone T) (exh : ∀ g, ∃ n, g ∈ T n) :
    ∃ D L : ℕ → Finset G, ∀ (Y : Type) [MulAction G Y] [MeasurableSpace Y]
      [StandardBorelSpace Y] [MeasurableConstSMul G Y],
      ∀ A : ℕ → Set Y, A 0 = Set.univ → (∀ i, MeasurableSet (A i)) →
        ∃ s : Stages G A, s.T = T ∧ s.D = D ∧ s.L = L := by
  obtain ⟨q,hq⟩ := lemma2 f
  exact ⟨q.D T,q.L T,fun Y _ _ _ _ => (hq Y).stages T ht inc exh⟩

variable [Countable G] [StandardBorelSpace X] [MeasurableConstSMul G X]

/-- Theorems A and B. The same Borel relation works for every set on the
list, every finite test and every probability invariant on the restriction. -/
theorem theoremsAB {B : ℕ → Finset G} (f : LeftFolner B)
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
          PartialInvariant G (A i) ν → ν (A i ∩ Z) = 1) ∧
        Hyperfinite (fun x y : Z => y.val ∈ MulAction.orbit G x.val) := by
  exact theoremsAB_of_fixing f Priority.fixing A h0 ha

end SparseErrors
