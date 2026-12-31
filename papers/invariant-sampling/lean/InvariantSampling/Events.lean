import InvariantSampling.Statements
import InvariantSampling.AtomKernels
import InvariantSampling.AveragingTightness

/-! Sections 4 and 5. The success event is measurable and its defect is
the sum of the absolute differences of the entries in the orbit. -/

open MeasureTheory Filter
namespace InvariantSampling

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω] {E : Setoid X}
  {μ : Measure Ω} [StandardBorelSpace X]

theorem defect_as_sum (a : Enumeration E) (r : Rows E) (W : Scheme E μ)
    (k : ℕ) (ω : Ω) {x y : X} (h : E.r x y) :
    defect r W k ω x y =
      ∑' z : {z // E.r x z},
        |(average r W k ω x).real {z.val} - (average r W k ω y).real {z.val}| :=
  variation_eq_class_sum a h (average_supported r W k ω x) (average_supported r W k ω y)

theorem measurable_success (r : Rows E) (W : Scheme E μ) (L : Loss) (x y : X) :
    MeasurableSet {ω | Summable fun k => L.Φ (defect r W k ω x y)} := by
  have h (s : Finset ℕ) :
      Measurable fun ω => ∑ k ∈ s, L.Φ (defect r W k ω x y) :=
    Finset.measurable_sum _ fun k _ => L.mono.measurable.comp (measurable_defect r W k x y)
  exact measurableSet_exists_tendsto (l := atTop) h

omit [StandardBorelSpace X] in
/-- One fixed pair has zero probability of success, after the weights and
the loss have been specified, but before sampling the outcome. -/
theorem pair_fails [StandardBorelSpace Ω] [IsProbabilityMeasure μ] {r : Rows E} {L : Loss}
    (h : ¬ RandomSuccess r L) (W : Scheme E μ) :
    ∃ x y, E.r x y ∧ ∀ᵐ ω ∂μ, ¬ Summable fun k => L.Φ (defect r W k ω x y) := by
  have hn : ¬ Succeeds r W L :=
    fun hs => h ⟨Ω, inferInstance, inferInstance, μ, inferInstance, W, hs⟩
  unfold Succeeds at hn
  push Not at hn
  obtain ⟨x, y, hr, hz⟩ := hn
  refine ⟨x, y, hr, ?_⟩
  rw [ae_iff]
  simpa using hz

end InvariantSampling
