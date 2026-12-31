import Paper1.TheoremB
import Paper1.TheoremCa
import Paper1.Lemma41
import Paper1.Means
import Paper1.Equidecomposition
import Paper1.Schreier
import Paper1.Corollary93
import Paper1.Theorem95

/-!
# Paper 1: statements with the hypotheses of the text

The proofs in the parent namespace allow some empty sets or weaker topological assumptions.
These statements retain the hypotheses from the start of each section as well as those
in the numbered results.
-/

namespace Paper1.Printed

open Topology TopologicalSpace

section

variable {V : Type*}

/-- Theorem B. A single Borel matching works for the given nonempty family of topologies. -/
theorem theoremB [MeasurableSpace V] [StandardBorelSpace V] (G : SimpleGraph V)
    (hG : MeasurableSet {p : V × V | G.Adj p.1 p.2}) (hlf : ∀ v, {w | G.Adj v w}.Finite)
    {e : ℝ} (he : 0 < e) {t₀ : ℕ} (ht₀ : 1 ≤ t₀) (hT : T G e t₀)
    {𝒯 : Set (TopologicalSpace V)} (_htop : 𝒯.Nonempty) (h𝒯 : 𝒯.Countable) (hP : ∀ t ∈ 𝒯, @PolishSpace V t)
    (hB : ∀ t ∈ 𝒯, @BorelSpace V t _) {𝒞 : Set G.ConnectedComponent} (h𝒞 : 𝒞.Countable) :
    ∃ Y : Set V, MeasurableSet Y ∧ IsInvariant G Y ∧ (∀ c ∈ 𝒞, c.supp ⊆ Y) ∧
      (∀ t ∈ 𝒯, @IsMeagre V t Yᶜ) ∧ ∃ M, IsBorelPerfectMatching G Y M :=
  Paper1.theoremB G hG hlf he ht₀ hT h𝒯 hP hB h𝒞

variable {ι : Type*} [TopologicalSpace V]

/-- Theorem C(a). Some clopen partition passes every finite test exactly when a matching exists. -/
theorem theoremC_a [T2Space V] (_hbase : IsTopologicalBasis {C : Set V | IsClopen C})
    (h : ι → PartialHomeomorph V V) (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x)
    (hLS : LS h) : (∃ P, ClopenMatchingOn h Set.univ P) ↔
      ∃ 𝒬 : Set (Set V), IsCellPartition h 𝒬 ∧
        ∀ J : Finset (Set V), (J : Set (Set V)) ⊆ 𝒬 → PassesTest h J :=
  Paper1.theoremC_a h hne hLS

/-- Theorem C(a). For a finite partition the single test on all cells suffices. -/
theorem theoremC_a_finite [T2Space V] (_hbase : IsTopologicalBasis {C : Set V | IsClopen C})
    (h : ι → PartialHomeomorph V V)
    (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h) {𝒬 : Finset (Set V)}
    (h𝒬 : IsCellPartition h (𝒬 : Set (Set V))) :
    (PassesTest h 𝒬 ↔ ∀ J ⊆ 𝒬, PassesTest h J) ∧
      (PassesTest h 𝒬 → ∃ P, ClopenMatchingOn h Set.univ P) :=
  Paper1.theoremC_a_finite h hne hLS h𝒬

end

/-- Theorem C(a). For vanishing mesh, success at one level gives eventual success. -/
theorem theoremC_a_compact {V ι : Type*} [MetricSpace V] [CompactSpace V]
    (_hbase : IsTopologicalBasis {C : Set V | IsClopen C})
    (h : ι → PartialHomeomorph V V) (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h)
    (𝒬 : ℕ → Finset (Set V)) (h𝒬 : ∀ n, IsCellPartition h (𝒬 n : Set (Set V)))
    (hmesh : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ C ∈ 𝒬 n, Metric.diam C < ε) :
    ((∃ P, ClopenMatchingOn h Set.univ P) ↔ ∃ n, PassesTest h (𝒬 n)) ∧
      ((∃ P, ClopenMatchingOn h Set.univ P) → ∃ N, ∀ n ≥ N, PassesTest h (𝒬 n)) :=
  Paper1.theoremC_a_compact h hne hLS 𝒬 h𝒬 hmesh

section

variable {V ι : Type*} [TopologicalSpace V]

/-- Lemma 4.1. Choose the neighborhood before the subset, with a positive list bound in the bounded case. -/
theorem lemma41 [T2Space V] (hbase : TopologicalSpace.IsTopologicalBasis {C : Set V | IsClopen C})
    (h : ι → PartialHomeomorph V V) (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h) {W : Set V}
    (hW : IsClopen W) {e : ℝ} (he : 0 < e) (hT : T ((labelGraph h).induce W) e 1) :
    (∀ x ∈ W, ∃ U δ, LocalRemoval h W e x U δ) ∧
    (∀ Δ : ℕ, 0 < Δ → (∀ v ∈ W, {s | v ∈ signedDom h s ∧ instruction h s v ∈ W}.encard ≤ Δ) →
      ∀ x ∈ W, ∃ U, LocalRemoval h W e x U ((e ^ 2 / (12 * Δ * (Δ + 1))) ^ 2)) ∧
    (((labelGraph h).induce W).IsBipartite →
      ∀ x ∈ W, ∃ U, LocalRemoval h W e x U (e ^ 3 / (2 * (2 + e) ^ 2 + e ^ 3))) := by
  obtain ⟨h₁, h₂, h₃⟩ := lemma41_statement hbase h hne hLS hW he hT
  exact ⟨h₁, fun Δ _ => h₂ Δ, h₃⟩

end

section

variable {Γ X : Type*} [Group Γ] [MulAction Γ X]

/-- Theorem 8.1. The four alternatives for a nonempty space are equivalent. -/
theorem theorem81 [TopologicalSpace X] [ContinuousConstSMul Γ X] [T2Space X] [RegularSpace X]
    [Countable X] [Nonempty X] :
    [¬HasInvariantProb Γ (Set.univ : Set (Set X)),
      ¬HasInvariantProb Γ {E : Set X | IsClopen E},
      ∃ m, 2 ≤ m ∧ ∃ (S : Finset Γ) (P : Γ → Fin m → Set X),
        IsDecomposition S P ∧ ∀ s j, IsClopen (P s j),
      ∀ m, 2 ≤ m → ∃ (S : Finset Γ) (P : Γ → Fin m → Set X),
        IsDecomposition S P ∧ ∀ s j, IsClopen (P s j)].TFAE :=
  Paper1.theorem81

/-- Corollary 8.2. One set of moves works for every free action on a nonempty space. -/
theorem corollary82_nonamenable.{u, v} {Γ : Type u} [Group Γ] (hΓ : ¬IsAmenable Γ) {m : ℕ}
    (hm : 2 ≤ m) : ∃ S : Finset Γ, (1 : Γ) ∈ S ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧
      ∀ (X : Type v) [MulAction Γ X] [TopologicalSpace X] [ContinuousConstSMul Γ X] [T2Space X]
        [RegularSpace X] [Countable X] [Nonempty X], IsFreeAction Γ X →
        ∃ P : Γ → Fin m → Set X, IsDecomposition S P ∧ ∀ s j, IsClopen (P s j) := by
  obtain ⟨S, h1, hi, hs⟩ := Paper1.corollary82_nonamenable.{u, v} hΓ hm
  exact ⟨S, h1, hi, fun X _ _ _ _ _ _ _ hf => hs X hf⟩

variable [TopologicalSpace X] [ContinuousConstSMul Γ X]

/-- Corollary 8.3. The four invariant probability and mean conditions agree on a nonempty space. -/
theorem corollary83 [T2Space X] [RegularSpace X] [Countable X] [Nonempty X] :
    [HasInvariantProb Γ (Set.univ : Set (Set X)), HasInvariantProb Γ {E : Set X | IsClopen E},
      HasInvariantMean Γ X, HasInvariantMeasure Γ X].TFAE :=
  Paper1.corollary83

/-- Corollary 8.4. The three tests agree for nonempty clopen sets when the first is paradoxical. -/
theorem corollary84 [T2Space X] [RegularSpace X] [Countable X] [Nonempty X] {P Q : Set X}
    (_hp : P.Nonempty) (_hq : Q.Nonempty) (hP : IsClopen P)
    (hQ : IsClopen Q) (hpar : Paradoxical Γ P) :
    [Equidecomposable Γ Set.univ P Q, Equidecomposable Γ {E | IsClopen E} P Q,
      (∃ T : Finset Γ, P ⊆ ⋃ t ∈ T, (fun x => t • x) '' Q) ∧
        ∃ U : Finset Γ, Q ⊆ ⋃ u ∈ U, (fun x => u • x) '' P].TFAE :=
  Paper1.corollary84 hP hQ hpar

/-- Corollary 8.5. A clopen matching by generators exists on the nonempty space. -/
theorem corollary85 [T2Space X] [RegularSpace X] [Countable X] [Nonempty X] (hΓ : ¬IsAmenable Γ)
    (hfree : IsFreeAction Γ X) {S : Finset Γ} (h1 : (1 : Γ) ∉ S) (hinv : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set Γ) = ⊤) :
    ∃ P : Γ → Set X, (∀ s, IsClopen (P s)) ∧ ∀ x, ∃! p : Γ × Bool, p.1 ∈ S ∧ x ∈ movePiece P p :=
  Paper1.corollary85 hΓ hfree h1 hinv hgen

/-- Corollary 8.5. The same matching can be given by locally constant choices. -/
theorem corollary85_involution [T2Space X] [RegularSpace X] [Countable X] [Nonempty X] (hΓ : ¬IsAmenable Γ)
    (hfree : IsFreeAction Γ X) {S : Finset Γ} (h1 : (1 : Γ) ∉ S) (hinv : ∀ s ∈ S, s⁻¹ ∈ S)
    (hgen : Subgroup.closure (S : Set Γ) = ⊤) :
    ∃ (τ : X ≃ₜ X) (c : X → Γ), IsLocallyConstant c ∧ (∀ x, c x ∈ S ∧ τ x = c x • x) ∧
      (∀ x, τ (τ x) = x) ∧ ∀ x, τ x ≠ x :=
  Paper1.corollary85_involution hΓ hfree h1 hinv hgen

end

/-- Corollary 9.3. For at least two copies the two piece numbers coincide. -/
theorem corollary93_pieces {Γ X : Type*} [Group Γ] [Countable Γ] [TopologicalSpace X] [IsCantor X]
    {α : Act Γ X} (h : Act.ExtensionsSuffice.{0} α) (m : ℕ) (_hm : 2 ≤ m) :
    pieceNumber Γ {E : Set α.Space | IsClopen E} m = pieceNumber Γ (Set.univ : Set (Set Γ)) m :=
  Paper1.corollary93_pieces h m

universe u v
section

variable {Γ : Type u} {X : Type v} [Group Γ] [MulAction Γ X] [TopologicalSpace X]
  [ContinuousConstSMul Γ X] {D : SubMulAction Γ X}

/-- Theorem 9.5. One extension of the nonempty space has the required singleton fibers and solutions. -/
theorem theorem95 [Countable Γ] [Nonempty X] [CompactSpace X] [MetrizableSpace X] [ZeroDimensionalSpace X]
    (hDc : (D : Set X).Countable) (hD : Dense (D : Set X)) :
    ∃ (Y : Type (max u v)) (_ : TopologicalSpace Y) (_ : MulAction Γ Y)
      (_ : ContinuousConstSMul Γ Y) (π : Y → X) (s : D → Y), IsFineExtension D π s ∧
        ((∀ x : X, ¬IsOpen ({x} : Set X)) → ∀ y : Y, ¬IsOpen ({y} : Set Y)) ∧
        (IsFreeAction Γ X → IsFreeAction Γ Y) ∧
        (MulAction.IsMinimal Γ X → MulAction.IsMinimal Γ Y) :=
  Paper1.theorem95 hDc hD
end

end Paper1.Printed
