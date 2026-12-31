import Paper5.AmenableComparison
import Paper5.Boundary
import Paper5.ExtensionExact

/-!
# Statements under the standing assumptions of Paper 5

Theorem A treats positive stack sizes. Its divisibility implication also
applies at infinite period, encoded by zero. Lemmas 1 and 12 use the
printed ranges for the rank and the group. In Proposition 13 one extension
has to work for all finite coefficient rings.
-/

namespace Paper5.Printed
open TopologicalSpace

/-- Theorem A(b). Necessity is unconditional. A finite period gives a
single threshold for all unequal positive counts. -/
theorem theoremA_b {Γ X : Type} [Group Γ] [Countable Γ] [TopologicalSpace X] [Nonempty X]
    [CompactSpace X] [MetrizableSpace X] [ZeroDimensionalSpace X]
    [MulAction Γ X] [ContinuousConstSMul Γ X] :
    (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → Equidecomp Γ X i j → (period Γ X : ℤ) ∣ (j : ℤ) - i) ∧
    (0 < period Γ X → ∃ q : ℕ, 1 ≤ q ∧ ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i ≠ j →
      (Equidecomp Γ X i j ↔ q ≤ i ∧ q ≤ j ∧ (period Γ X : ℤ) ∣ (j : ℤ) - i)) := by
  refine ⟨fun _ _ _ _ h => h.dvd, fun hp => ?_⟩
  obtain ⟨q, first, spectrum⟩ := Paper5.theoremA_b hp
  exact ⟨q, first.1.1, spectrum⟩

/-- Theorem A, §1.1. Charges, the stack spectrum, two disjoint copies
and comparison for topologically amenable actions. -/
theorem theoremA {Γ X : Type} [Group Γ] [Countable Γ] [TopologicalSpace X] [Nonempty X]
    [CompactSpace X] [MetrizableSpace X] [ZeroDimensionalSpace X]
    [MulAction Γ X] [ContinuousConstSMul Γ X] :
    (period Γ X = 0 ↔ Nonempty (ClopenCharge Γ X ℝ)) ∧
    ((∀ i j : ℕ, 1 ≤ i → 1 ≤ j → Equidecomp Γ X i j → (period Γ X : ℤ) ∣ (j : ℤ) - i) ∧
      (0 < period Γ X → ∃ q : ℕ, 1 ≤ q ∧ ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i ≠ j →
        (Equidecomp Γ X i j ↔ q ≤ i ∧ q ≤ j ∧ (period Γ X : ℤ) ∣ (j : ℤ) - i))) ∧
    (TwoCopies Γ X →
      (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (period Γ X : ℤ) ∣ (j : ℤ) - i → Equidecomp Γ X i j) ∧
      ∀ m ≥ 2, OneOpen Γ X m) ∧
    (TopologicallyAmenable Γ X → ¬ HasInvariantProbability Γ X → TwoCopies Γ X) :=
  ⟨theoremA_a.1, theoremA_b, fun h =>
    ⟨fun i j hi hj => ((theoremA_c h).1 i j hi hj).mpr, (theoremA_c h).2⟩, theoremA_d⟩

/-- Lemma 1, §3.2. Both charges are stated on clopen sets. -/
theorem lemma1 (κ : Type*) [Fintype κ] (hr : 2 ≤ Fintype.card κ) :
    Nonempty (ClopenCharge (FreeGroup κ) (Paper4.Word κ) ℤ) ∧
    Nonempty (ClopenCharge (FreeGroup κ) (Paper4.ends κ) (ZMod (Fintype.card κ - 1))) := by
  let _ : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  exact ⟨⟨(lemma1a κ).toClopen⟩, ⟨(lemma1b κ).toClopen⟩⟩

/-- Theorems B and C(c), §1.2. Two equivariant measurable equivalences
from one common action give an equivariant measurable equivalence between
the two targets. -/
theorem pairwise_borel {Γ X Y Z : Type*} [Group Γ] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] [MulAction Γ X] [MulAction Γ Y] [MulAction Γ Z]
    (e : X ≃ᵐ Y) (f : X ≃ᵐ Z) (he : ∀ (g : Γ) x, e (g • x) = g • e x)
    (hf : ∀ (g : Γ) x, f (g • x) = g • f x) : ∃ t : Y ≃ᵐ Z, ∀ (g : Γ) y, t (g • y) = g • t y := by
  refine ⟨e.symm.trans f, ?_⟩
  intro g y
  change f (e.symm (g • y)) = g • f (e.symm y)
  rw [← hf]
  apply congrArg f
  apply e.injective
  rw [he, e.apply_symm_apply, e.apply_symm_apply]

open scoped Pointwise

/-- Lemma 12, §10.1. The choice of separated sets and its finite window
depend only on the group and the finite symmetric set. -/
theorem lemma12 {Γ : Type} [Group Γ] [Countable Γ] [Infinite Γ] {S : Finset Γ}
    (h1 : (1 : Γ) ∉ S) (hsym : ∀ s ∈ S, s⁻¹ ∈ S) :
    (∀ (Z : Type) [TopologicalSpace Z] [Nonempty Z] [CompactSpace Z] [MetrizableSpace Z]
      [ZeroDimensionalSpace Z] [MulAction Γ Z] [ContinuousConstSMul Γ Z],
      Paper1.IsFreeAction Γ Z → ∃ k : Z → Coloring S, Continuous k ∧
        ∀ (g : Γ) z, k (g • z) = g • k z) ∧
    (∃ N : Coloring S → Set Γ, ∃ F : Set Γ, F.Finite ∧
      (∀ c, ∀ x ∈ N c, ∀ y ∈ N c, x⁻¹ * y ∉ S) ∧
      (∀ c x, ∃ s ∈ insert (1 : Γ) (S : Set Γ), x * s ∈ N c) ∧
      (∀ (g : Γ) c, N (g • c) = g • N c) ∧
      (∀ (c d : Coloring S) (x : Γ), (∀ t ∈ F, c.1 (x * t) = d.1 (x * t)) →
        (x ∈ N c ↔ x ∈ N d))) := by
  constructor
  · intro Z _ _ _ _ _ _ _ hf
    exact Coloring.exists_equivariant h1 hsym hf
  · obtain ⟨N, F, fin, sep, cover, eqv, localTest, _⟩ := Coloring.separated_sets hsym
    exact ⟨N, F, fin, sep, cover, eqv, localTest⟩

/-- §10.5. The image is closed and contains the orbit of the image
of any point, which is dense by minimality. -/
theorem onto_minimal {Γ X B : Type*} [Group Γ] [TopologicalSpace X] [Nonempty X] [CompactSpace X]
    [TopologicalSpace B] [T2Space B] [MulAction Γ X] [MulAction Γ B] [MulAction.IsMinimal Γ B]
    (p : C(X,B)) (he : ∀ (g : Γ) x, p (g • x) = g • p x) : Function.Surjective p := by
  let x : X := Classical.arbitrary X
  have hc : IsClosed (Set.range p) := (isCompact_range p.continuous).isClosed
  have ho : MulAction.orbit Γ (p x) ⊆ Set.range p := by
    rintro _ ⟨g, rfl⟩
    exact ⟨g • x, he g x⟩
  intro y
  exact closure_minimal ho hc (MulAction.dense_orbit Γ (p x) y)

section
variable {Γ B Z : Type} [Group Γ] [Countable Γ] [Infinite Γ]
  [TopologicalSpace B] [Nonempty B] [CompactSpace B] [MetrizableSpace B] [ZeroDimensionalSpace B]
  [MulAction Γ B] [ContinuousConstSMul Γ B] [MulAction.IsMinimal Γ B]
  [TopologicalSpace Z] [Nonempty Z] [CompactSpace Z] [MetrizableSpace Z] [ZeroDimensionalSpace Z]
  [MulAction Γ Z] [ContinuousConstSMul Γ Z]

/-- Proposition 13 including surjectivity of the projection proved in §10.5. -/
theorem proposition13_onto (hf : Paper1.IsFreeAction Γ Z) (k : ℕ)
    (hb : period Γ B = k) (hp : period Γ (B × Z) = k) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Paper1.IsCantor X) (_ : MulAction Γ X)
      (_ : ContinuousConstSMul Γ X), Paper1.IsFreeAction Γ X ∧ MulAction.IsMinimal Γ X ∧
      period Γ X = k ∧ (∃ p : C(X,B), Function.Surjective p ∧ ∀ (g : Γ) x, p (g • x) = g • p x) ∧
      (ExactGroup.{0,0} Γ → TopologicallyAmenable Γ X) ∧
      ∀ (R : Type) [CommRing R] [Finite R],
        Nonempty (ClopenCharge Γ (B × Z) R) → Nonempty (ClopenCharge Γ X R) := by
  have eq := hp.trans hb.symm
  by_cases hex : ExactGroup.{0,0} Γ
  · obtain ⟨X,t,c,a,u,hfree,hm,hk,ha,⟨p,he⟩,charges⟩ := Insert.minimal_extension_exact hex hf eq
    refine ⟨X,t,c,a,u,hfree,hm,hk.trans hb,⟨p,onto_minimal p he,he⟩,fun _ => ha,?_⟩
    rintro R _ _ ⟨ν⟩
    exact (charges R ν.toCharge).map Charge.toClopen
  · obtain ⟨X,t,c,a,u,hfree,hm,hk,⟨p,he⟩,charges⟩ := Insert.minimal_extension hf eq
    refine ⟨X,t,c,a,u,hfree,hm,hk.trans hb,⟨p,onto_minimal p he,he⟩,fun h => (hex h).elim,?_⟩
    rintro R _ _ ⟨ν⟩
    exact (charges R ν.toCharge).map Charge.toClopen

/-- Proposition 13, §10. The extension works for every finite coefficient
ring simultaneously. Exactness permits a topologically amenable choice. -/
theorem proposition13 (hf : Paper1.IsFreeAction Γ Z) (k : ℕ)
    (hb : period Γ B = k) (hp : period Γ (B × Z) = k) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : Paper1.IsCantor X) (_ : MulAction Γ X)
      (_ : ContinuousConstSMul Γ X), Paper1.IsFreeAction Γ X ∧ MulAction.IsMinimal Γ X ∧
      period Γ X = k ∧ (∃ p : C(X,B), ∀ (g : Γ) x, p (g • x) = g • p x) ∧
      (ExactGroup.{0,0} Γ → TopologicallyAmenable Γ X) ∧
      ∀ (R : Type) [CommRing R] [Finite R],
        Nonempty (ClopenCharge Γ (B × Z) R) → Nonempty (ClopenCharge Γ X R) := by
  obtain ⟨X,t,c,a,u,hfree,hm,hk,⟨p,_,he⟩,ha,charges⟩ := proposition13_onto hf k hb hp
  exact ⟨X,t,c,a,u,hfree,hm,hk,⟨p,he⟩,ha,charges⟩

end
end Paper5.Printed
