import SparseErrors.Merge

/-! # §3. Bounds chosen before the action and the two conclusions for one relation -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

open Priority MeasureTheory

/-- Lemma 2 from the finite priority test case of Lemma 1. The group
bounds are fixed even before the action and the standard Borel space. -/
theorem lemma2_of_labeling {B : ℕ → Finset G} (f : LeftFolner B) :
    ∃ q : Bounds G, ∀ (X : Type) [MulAction G X] [MeasurableSpace X]
      [StandardBorelSpace X] [MeasurableConstSMul G X],
        Labeling G X → Enlargement q X := by
  have ex (V : Finset G) (h : ℕ) : ∃ Q : Finset G, 1 ∈ V → ∃ s : Shape V h, s.Q = Q := by
    by_cases one : 1 ∈ V
    · obtain ⟨s⟩ := shape f V one h
      exact ⟨_,fun _ => ⟨s,rfl⟩⟩
    exact ⟨∅,fun e => (one e).elim⟩
  choose W hw using ex
  let q : Bounds G := {
    displacement := fun D T h => (W (D*T) h * D)⁻¹ * (W (D*T) h * D)
    moves := fun D T h =>
      let R := W (D*T) h * (D*T)
      (R⁻¹ * R) ^ (R * R⁻¹).card }
  refine ⟨q,?_⟩
  intro X _ _ _ _ label D r A ma T one h pos
  have v : 1 ∈ D*T := Finset.mem_mul.mpr ⟨1,r.one,1,one,one_mul _⟩
  obtain ⟨s,hs⟩ := hw _ h v
  obtain ⟨c,mc,move,m,t⟩ := Priority.agreement label _ v pos s A ma
  have e := merge r pos one s.one A ma mc move t
  rw [hs] at e
  exact e

variable [StandardBorelSpace X] [MeasurableConstSMul G X] [Countable G]

/-- Theorems A and B for a single relation. The remaining input is the
finite priority labeling and transfer rule from Section 2. -/
theorem theoremsAB_of_labeling {B : ℕ → Finset G} (f : LeftFolner B)
    (label : Priority.Labeling G X)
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
  obtain ⟨q,hq⟩ := lemma2_of_labeling f
  exact theoremsAB_of_enlargement (hq X label) A h0 ha

end SparseErrors
