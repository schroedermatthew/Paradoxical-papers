import Paper10.Completion
import Paper10.Remarks
import Paper10.Rotation

/-!
# Paper 10. Two consequences for sets measurable in the completion (Section 1)

An almost everywhere perfect matching implies the measurable Tutte inequality. Condition (2) bounds
the mass of an independent set in terms of the mass of its neighbors. In each reduction to Borel sets
we discard whole components, so the neighborhoods of the remaining vertices are unchanged.
-/

namespace Paper10

open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} {G : SimpleGraph X}

/-- **Section 1.1.** If a matching measurable for the completion covers almost every vertex, then
`ω(A) ≤ μ(A)` for every set `A` measurable for the completion. -/
theorem omega_le_of_matching_completed [StandardBorelSpace X] (hG : R.IsGraph G) {m : X → X}
    (hm : IsMatching G m) (hmm : NullMeasurable m μ) (hcov : ∀ᵐ x ∂μ, m x ≠ x)
    {A : Set X} (hA : NullMeasurableSet A μ) : omega μ G A ≤ μ A := by
  obtain ⟨m', hm', hmm', heq⟩ := exists_borel_matching hG hm hmm.aemeasurable
  obtain ⟨B, Z, hB, -, hZ0, hZs, hAB⟩ := R.exists_borel hA
  have hae : A =ᵐ[μ] B := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ0] with x hx using hAB x hx
  rw [omega_congr_off hG hZs hZ0 hAB, measure_congr hae]
  apply omega_le_of_matching hG hm' hmm' _ hB
  filter_upwards [heq, hcov] with x hx hcx using hx ▸ hcx

/-- **Section 1.2.** Condition (2) gives `μ(I) ≤ c μ(N(I))` for every independent set `I` measurable
for the completion. -/
theorem measure_independent_le_completed [MeasurableEq X] [IsFiniteMeasure μ] (hG : R.IsGraph G) {c : ℝ}
    (hc : ∀ A, NullMeasurableSet A μ → (omega μ G A).toReal ≤ c * μ.real A)
    {I : Set X} (hI : NullMeasurableSet I μ) (hind : ∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y) :
    μ.real I ≤ c * μ.real {y | ∃ x ∈ I, G.Adj x y} := by
  obtain ⟨B, Z, hB, hZ, hZ0, hZs, hIB⟩ := R.exists_borel hI
  -- The Borel set B may have edges inside Z. Its part outside Z is a subset of I.
  have hsub : B \ Z ⊆ I := fun x hx => (hIB x hx.2).2 hx.1
  have hae := measure_eq_zero_iff_ae_notMem.1 hZ0
  have hset : I =ᵐ[μ] B \ Z := by
    filter_upwards [hae] with x hx
    exact ⟨fun hi => ⟨(hIB x hx).1 hi, hx⟩, fun hb => hsub hb⟩
  have hnbr : {y | ∃ x ∈ I, G.Adj x y} =ᵐ[μ] {y | ∃ x ∈ B \ Z, G.Adj x y} := by
    filter_upwards [hae] with y hy
    constructor
    · rintro ⟨x, hx, e⟩
      have hxZ : x ∉ Z := fun hz => hy (hZs x y (hG.rel e) hz)
      exact ⟨x, ⟨(hIB x hxZ).1 hx, hxZ⟩, e⟩
    · rintro ⟨x, hx, e⟩
      exact ⟨x, hsub hx, e⟩
  rw [measureReal_congr hset, measureReal_congr hnbr]
  exact measure_independent_le hG ((strictTutte_iff hG).2 hc) (hB.diff hZ)
    (fun x hx y hy => hind x (hsub hx) y (hsub hy))

end Paper10
