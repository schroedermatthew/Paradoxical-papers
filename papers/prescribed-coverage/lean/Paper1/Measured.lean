import Paper1.Theorem91
import Paper1.SingletonFibers
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Paper 1: generic actions with an invariant probability (end of Section 9.1)

The actions with an invariant Borel probability form a closed subspace. For a generic action in this
subspace every Borel solution of a finite system can be replaced by a clopen solution.
-/

namespace Paper1

open Topology TopologicalSpace MeasureTheory

universe u v w

/-! ### Actions with an invariant probability -/

section Invariant

variable {Γ X : Type*} [Group Γ] [TopologicalSpace X] [MeasurableSpace X]

variable (Γ X) in
/-- **The actions with an invariant Borel probability.** -/
def measuredActions : Set (Act Γ X) :=
  {α | ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∀ g, μ.map (α.map g) = μ}

/-- Two finite Borel measures on a compact metrizable zero-dimensional space are equal if they agree on
clopen sets. -/
theorem measure_ext_clopen [BorelSpace X] [CompactSpace X] [MetrizableSpace X]
    [ZeroDimensionalSpace X] {μ ν : Measure X} [IsFiniteMeasure μ]
    (h : ∀ C : Set X, IsClopen C → μ C = ν C) : μ = ν := by
  refine ext_of_generate_finite {C : Set X | IsClopen C} ?_ ?_ (fun C hC => h C hC)
    (h _ isClopen_univ)
  · rw [BorelSpace.measurable_eq (α := X)]
    exact isTopologicalBasis_isClopen.borel_eq_generateFrom
  · exact fun C hC D hD _ => IsClopen.inter hC hD

/-- **The actions with an invariant probability form a closed set** (Section 9.1). By weak compactness of
probabilities a subsequence of the invariant probabilities converges. Along a convergent sequence of actions
the preimages of a fixed clopen set are eventually those for the limit, so the limit is invariant. -/
theorem isClosed_measuredActions [Countable Γ] [BorelSpace X] [CompactSpace X] [MetrizableSpace X]
    [ZeroDimensionalSpace X] : IsClosed (measuredActions Γ X) := by
  refine IsSeqClosed.isClosed fun β α hβ hlim => ?_
  choose m hm hinv using hβ
  -- a subsequence with a weak limit
  let P : ℕ → ProbabilityMeasure X := fun n => ⟨m n, hm n⟩
  obtain ⟨μ, φ, hφ, hμ⟩ := CompactSpace.tendsto_subseq P
  have hC : ∀ C : Set X, IsClopen C →
      Filter.Tendsto (fun n => m (φ n) C) Filter.atTop (𝓝 ((μ : Measure X) C)) := fun C hC =>
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ
      (by rw [hC.frontier_eq, measure_empty])
  refine ⟨μ, inferInstance, fun g => measure_ext_clopen fun C hCC => ?_⟩
  have hgC : IsClopen (α.map g ⁻¹' C) := hCC.preimage (α.map g).continuous
  rw [Measure.map_apply (α.map g).continuous.measurable hCC.isOpen.measurableSet]
  refine tendsto_nhds_unique (hC _ hgC) ((hC C hCC).congr' ?_)
  filter_upwards [(hlim.comp hφ.tendsto_atTop).eventually (α.eventually_preimage g hCC)] with n hn
  have h2 : m (φ n) ((β (φ n)).map g ⁻¹' C) = m (φ n) C := by
    rw [← Measure.map_apply ((β (φ n)).map g).continuous.measurable hCC.isOpen.measurableSet,
      hinv (φ n) g]
  rw [← h2]
  exact congrArg _ hn

end Invariant

/-! ### Borel solutions -/

/-- If the sets `B l` are Borel, clopen subsets of the space of codes have Borel traces, since each
coordinate of a code is Borel. -/
theorem CodeSpace.measurableSet_preimage_lift {Γ Λ D X : Type*} [Group Γ] [MulAction Γ D]
    [MulAction Γ X] [TopologicalSpace X] [CompactSpace X] [ZeroDimensionalSpace X]
    [MeasurableSpace D] {j : D →[Γ] X} {B : Λ → Set D}
    (hj : ∀ U : Set X, IsClopen U → MeasurableSet (j ⁻¹' U))
    (hB : ∀ (g : Γ) l, MeasurableSet {x | g⁻¹ • x ∈ B l}) {K : Set (CodeSpace j B)}
    (hK : IsClopen K) : MeasurableSet (CodeSpace.lift j B ⁻¹' K) :=
  CodeSpace.trace_of_isClopen MeasurableSet (fun _ h => h.compl) (fun _ _ h h' => h.inter h') hj hB hK

/-- **Encoding a Borel solution** (end of Section 9.1). It gives a clopen solution on a compact metrizable
zero-dimensional extension `Y` of `X`, and a Borel equivariant map from `X` to `Y`. This map carries
invariant probabilities to `Y`. -/
theorem exists_extension_of_borel_solution {Γ : Type u} {X : Type v} {N : Type w} [Group Γ]
    [Countable Γ] [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [ZeroDimensionalSpace X]
    [MulAction Γ X] [ContinuousConstSMul Γ X] [MeasurableSpace X] [BorelSpace X] {K : Type*}
    [Countable N] {𝓢 : System Γ K N} {c : K → Set X} (hc : ∀ k, IsClopen (c k)) {P : N → Set X}
    (hP : ∀ n, MeasurableSet (P n)) (h : Solves 𝓢 c P) :
    ∃ (Y : Type (max u v w)) (_ : TopologicalSpace Y) (_ : MulAction Γ Y)
      (_ : ContinuousConstSMul Γ Y) (_ : CompactSpace Y) (_ : MetrizableSpace Y)
      (_ : ZeroDimensionalSpace Y) (π : Y → X) (s : X → Y), IsExtension Γ π ∧
        (∃ Q : N → Set Y, (∀ n, IsClopen (Q n)) ∧ Solves 𝓢 (fun k => π ⁻¹' c k) Q) ∧
        (∀ (g : Γ) x, s (g • x) = g • s x) ∧ ∀ C : Set Y, IsClopen C → MeasurableSet (s ⁻¹' C) :=
  ⟨CodeSpace (MulActionHom.id Γ : X →[Γ] X) P, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, CodeSpace.proj,
    CodeSpace.lift (MulActionHom.id Γ : X →[Γ] X) P,
    CodeSpace.isExtension Function.surjective_id.denseRange,
    ⟨CodeSpace.coord, CodeSpace.isClopen_coord, CodeSpace.solves_coord hc h⟩, CodeSpace.lift_smul,
    fun _ hC => CodeSpace.measurableSet_preimage_lift (j := (MulActionHom.id Γ : X →[Γ] X))
      (fun _ hU => IsOpen.measurableSet (IsClopen.isOpen hU))
      (fun g l => (continuous_const_smul g⁻¹).measurable (hP l)) hC⟩

section Main

variable {Γ X : Type*} [Group Γ] [TopologicalSpace X] [IsCantor X] [MeasurableSpace X] [BorelSpace X]

/-- A map to a compact metrizable zero-dimensional space is Borel if preimages of clopen sets are Borel. -/
theorem measurable_of_isClopen {Z : Type*} [MeasurableSpace Z] {φ : Z → X}
    (h : ∀ C : Set X, IsClopen C → MeasurableSet (φ ⁻¹' C)) : Measurable φ := by
  have h2 : ‹MeasurableSpace X› = MeasurableSpace.generateFrom {C : Set X | IsClopen C} :=
    (BorelSpace.measurable_eq (α := X)).trans isTopologicalBasis_isClopen.borel_eq_generateFrom
  rw [h2]
  exact measurable_generateFrom h

/-- The approximation step for actions with an invariant probability and Borel solutions. The probability
is carried to the extension, to its product with a Cantor space, and to `X`. -/
theorem mem_closure_of_borel_solution [Countable Γ] (α : measuredActions Γ X) {k n : ℕ}
    {𝓢 : System Γ (Fin k) (Fin n)} {c : Fin k → Set X} (hc : ∀ i, IsClopen (c i))
    {P : Fin n → Set X} (hP : ∀ i, MeasurableSet (P i))
    (h : Solves (Z := (α : Act Γ X).Space) 𝓢 c P) :
    α ∈ closure {β : measuredActions Γ X | (β : Act Γ X).Solvable 𝓢 c} := by
  letI : MeasurableSpace (α : Act Γ X).Space := (inferInstance : MeasurableSpace X)
  haveI : BorelSpace (α : Act Γ X).Space := (inferInstance : BorelSpace X)
  have hc' : ∀ i, IsClopen (X := (α : Act Γ X).Space) (c i) := hc
  have hP' : ∀ i, MeasurableSet (α := (α : Act Γ X).Space) (P i) := hP
  obtain ⟨Y, _, _, _, _, _, _, π, s, hπ, ⟨Q, hQ, hQs⟩, hs, hsm⟩ :=
    exists_extension_of_borel_solution (X := (α : Act Γ X).Space) hc' hP' h
  haveI : Nonempty Y := by
    obtain ⟨x⟩ := (inferInstance : Nonempty (α : Act Γ X).Space)
    exact ⟨s x⟩
  have hfst : IsExtension Γ (fun y : Y × TrivialCantor => π y.1) :=
    ⟨hπ.continuous.comp continuous_fst, hπ.surjective.comp Prod.fst_surjective,
      fun g y => hπ.map_smul g y.1⟩
  refine mem_closure_solvable (ρ := fun β : measuredActions Γ X => (β : Act Γ X))
    IsInducing.subtypeVal α hfst hc
    ⟨fun i => Prod.fst ⁻¹' Q i, fun i => (hQ i).preimage continuous_fst,
      hQs.preimage (s := (Prod.fst : Y × TrivialCantor → Y)) fun _ _ => rfl⟩
    fun b => ⟨⟨Act.conj b, ?_⟩, rfl⟩
  -- the invariant probability of the transported action
  obtain ⟨μ, hμ, hinv⟩ := α.2
  obtain ⟨z₀⟩ := (inferInstance : Nonempty TrivialCantor)
  let φ : X → X := fun x => b (s x, z₀)
  have hφ : Measurable φ := measurable_of_isClopen fun C hC =>
    hsm {y : Y | b (y, z₀) ∈ C}
      (hC.preimage (b.continuous.comp (continuous_id.prodMk continuous_const)))
  refine ⟨μ.map φ, (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).2 hμ, fun g => ?_⟩
  have h3 : (Act.conj (Γ := Γ) b).map g ∘ φ = φ ∘ (α : Act Γ X).map g := by
    funext x
    change b (g • b.symm (b (s x, z₀))) = b (s ((α : Act Γ X).map g x), z₀)
    rw [b.symm_apply_apply]
    exact congrArg b (Prod.ext (hs g x).symm rfl)
  rw [Measure.map_map ((Act.conj (Γ := Γ) b).map g).continuous.measurable hφ, h3,
    ← Measure.map_map hφ ((α : Act Γ X).map g).continuous.measurable, hinv g]

/-- **Variant of Theorem 9.1 with an invariant probability** (end of Section 9.1). A countable group acts
on a Cantor space `X`. In the space of actions with an invariant Borel probability there is a dense `G_δ`
of actions with the following property, simultaneously for every finite system with clopen constants. If
the system has a solution by Borel sets, it has a clopen solution. -/
theorem theorem91_measured [Countable Γ] : ∃ 𝒢 : Set (measuredActions Γ X), IsGδ 𝒢 ∧ Dense 𝒢 ∧
    ∀ α ∈ 𝒢, ∀ (k n : ℕ) (𝓢 : System Γ (Fin k) (Fin n)) (c : Fin k → Set X),
      (∀ i, IsClopen (c i)) →
        (∃ P : Fin n → Set X, (∀ i, MeasurableSet (P i)) ∧
          Solves (Z := (α : Act Γ X).Space) 𝓢 c P) → (α : Act Γ X).Solvable 𝓢 c := by
  haveI : PolishSpace (measuredActions Γ X) := isClosed_measuredActions.polishSpace
  obtain ⟨𝒢, h1, h2, h3⟩ := exists_generic_actions
    (ρ := fun β : measuredActions Γ X => (β : Act Γ X)) continuous_subtype_val
  refine ⟨𝒢, h1, h2, fun α hα k n 𝓢 c hc h => ?_⟩
  obtain ⟨P, hP, h⟩ := h
  exact h3 α hα k n 𝓢 c hc (mem_closure_of_borel_solution α hc hP h)

end Main

end Paper1
