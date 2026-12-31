import SparseErrors.Agreement
import SparseErrors.Rounds

/-! Sections 1–4. Theorems A and B for one witness, conditional on Lemma 2. -/

namespace SparseErrors
open Filter Topology MeasureTheory
open scoped Classical Pointwise

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableEq X] [MeasurableConstSMul G X] [Countable G]

/-- The same F has the expansion and transfer conclusions of A, the density
    conclusion of B(a), and all the restriction conclusions of B(b).
    The single-set enlargement of Lemma 2 remains an explicit hypothesis. -/
theorem theoremsAB_of_enlargement {q : Bounds G} (e : Enlargement q X)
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
  obtain ⟨f, hf⟩ := exists_surjective_nat G
  let T (n : ℕ) := insert (1 : G) ((Finset.range n).image f)
  have inc : Monotone T := fun _ _ h => Finset.insert_subset_insert 1
    (Finset.image_subset_image (Finset.range_mono h))
  have exh : ∀ g, ∃ n, g ∈ T n := by
    intro g
    obtain ⟨n, rfl⟩ := hf g
    exact ⟨n + 1, Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem f (Finset.mem_range.mpr (Nat.lt_succ_self n)))⟩
  obtain ⟨s, _, _, _⟩ := e.stages T (fun _ => Finset.mem_insert_self ..) inc exh A h0 ha
  refine ⟨unionRel s.R, s.exhausts.equivalence, s.exhausts.borel_union,
    ⟨s.R, s.exhausts⟩, s.suborbit, ?_, s.uniform, agreement G (unionRel s.R), theoremB_b s⟩
  intro i S h hh
  obtain ⟨L, m, ht⟩ := s.final_transfer i S h hh
  exact ⟨L, m, ht, ht.toIsTransfer.expansion⟩

end SparseErrors
