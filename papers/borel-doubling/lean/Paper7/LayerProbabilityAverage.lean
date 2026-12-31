import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Paper 7, §14.4. Averaging over commuting periodic maps

Averaging over one cycle preserves the invariances already obtained.
For the countable family, intersect the decreasing closed sets of
probabilities fixed by the first k maps in the compact space of
probability measures. No convergence of the selected layers is needed.
-/

noncomputable section
open MeasureTheory Function Set
open scoped ENNReal
namespace Paper7.LayerProbability

variable {X : Type} [MeasurableSpace X] {n : ℕ}

/-- Average the pushforwards over one whole cycle. -/
def average (μ : ProbabilityMeasure X) (g : X → X) (hn : 0 < n) :
    ProbabilityMeasure X := by
  refine ⟨(n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, (μ : Measure X).map (g^[i]),⟨?_⟩⟩
  rw [smul_apply,smul_eq_mul,sum_apply]
  simp only [measure_univ,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top _)

private theorem map_avg (μ : ProbabilityMeasure X) (g : X → X) (hn : 0 < n)
    {f : X → X} (hf : Measurable f) :
    ((average μ g hn : ProbabilityMeasure X) : Measure X).map f =
      (n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, ((μ : Measure X).map (g^[i])).map f := by
  change ((n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, (μ : Measure X).map (g^[i])).map f = _
  rw [Measure.map_smul _ hf.aemeasurable, Measure.map_finset_sum hf.aemeasurable]

theorem average_fixed (μ : ProbabilityMeasure X) (g : X → X) (hg : Measurable g)
    (hn : 0 < n) (order : g^[n] = id) :
    (average μ g hn).map g = average μ g hn := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,map_avg μ g hn hg]
  let a := fun i : ℕ => (μ : Measure X).map (g^[i])
  have step (i : ℕ) : (a i).map g = a (i+1) := by
    unfold a
    rw [Measure.map_map hg (hg.iterate i),iterate_succ']
  have cycle : ∑ i ∈ Finset.range n, a (i+1) = ∑ i ∈ Finset.range n, a i := by
    have e : a n = a 0 := by unfold a; rw [order,iterate_zero]
    cases n with
    | zero => exact (Nat.lt_irrefl _ hn).elim
    | succ k =>
      rw [Finset.sum_range_succ (fun i => a (i+1)),Finset.sum_range_succ' a,e]
  change (n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, (a i).map g =
    (n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, a i
  simp only [step,cycle]

theorem average_keeps (μ : ProbabilityMeasure X) (g : X → X) (hg : Measurable g)
    (hn : 0 < n) {f : X → X} (hf : Measurable f)
    (comm : Function.Commute f g) (fixed : μ.map f = μ) :
    (average μ g hn).map f = average μ g hn := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,map_avg μ g hn hf]
  have inv : (μ : Measure X).map f = μ := congrArg ProbabilityMeasure.toMeasure fixed
  have step (i : ℕ) : ((μ : Measure X).map (g^[i])).map f = (μ : Measure X).map (g^[i]) := by
    have eq : f ∘ g^[i] = g^[i] ∘ f := funext (comm.iterate_right i)
    rw [Measure.map_map hf (hg.iterate i),eq,← Measure.map_map (hg.iterate i) hf,inv]
  simp only [step]
  rfl

/-- These finite averages start from any point, so no auxiliary
invariant measure is assumed. -/
theorem finite_fixed (x : X) (f : ℕ → X → X) (hf : ∀ i, Measurable (f i))
    (hn : 0 < n) (order : ∀ i, (f i)^[n] = id)
    (comm : ∀ i j, Function.Commute (f i) (f j)) (k : ℕ) :
    ∃ μ : ProbabilityMeasure X, ∀ i < k, μ.map (f i) = μ := by
  induction k with
  | zero => exact ⟨⟨Measure.dirac x,inferInstance⟩,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ k ih =>
    obtain ⟨μ,fixed⟩ := ih
    refine ⟨average μ (f k) hn,fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
    · exact average_keeps μ _ (hf k) hn (hf i) (comm i k) (fixed i h)
    · exact average_fixed μ _ (hf i) hn (order i)

variable [TopologicalSpace X] [BorelSpace X] [TopologicalSpace.MetrizableSpace X]

theorem simultaneous [CompactSpace X] (x : X) (f : ℕ → X → X)
    (hf : ∀ i, Continuous (f i)) (hn : 0 < n) (order : ∀ i, (f i)^[n] = id)
    (comm : ∀ i j, Function.Commute (f i) (f j)) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∀ i, MeasurePreserving (f i) μ μ := by
  let fixed := fun k : ℕ => {μ : ProbabilityMeasure X | ∀ i < k, μ.map (f i) = μ}
  have dec (k) : fixed (k+1) ⊆ fixed k :=
    fun _ h i hi => h i (Nat.lt_succ_of_lt hi)
  have nonempty (k) : (fixed k).Nonempty :=
    finite_fixed x f (fun i => (hf i).measurable) hn order comm k
  have closed (k) : IsClosed (fixed k) := by
    have e : fixed k = ⋂ i, ⋂ (_ : i < k),
        {μ : ProbabilityMeasure X | μ.map (f i) = μ} := by ext; simp [fixed]
    rw [e]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (ProbabilityMeasure.continuous_map (hf i)) continuous_id
  obtain ⟨μ,hμ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    fixed dec nonempty (closed 0).isCompact closed
  refine ⟨μ,inferInstance,fun i => ⟨(hf i).measurable,?_⟩⟩
  have eq : μ.map (f i) = μ := mem_iInter.mp hμ (i+1) i (Nat.lt_succ_self i)
  exact congrArg ProbabilityMeasure.toMeasure eq

end Paper7.LayerProbability
