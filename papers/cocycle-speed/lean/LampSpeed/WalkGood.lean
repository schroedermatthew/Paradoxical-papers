import LampSpeed.Walk

/-! Section 4. Good samples for the finite-word argument. -/

open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace LampSpeed.Walk

section
variable {Ω : Type} [MeasurableSpace Ω] {m : Measure Ω} [IsProbabilityMeasure m]

/-- The Markov bound for the length budget requires no independence. -/
private lemma cost_bound {S : Ω → Ω} (hs : MeasurePreserving S m m)
    {L : Ω → ℝ} (hL : Integrable L m) (hL0 : ∀ p, 0 ≤ L p)
    (K : ℕ) (hK : 0 < K) (hmean : ∫ p, L p ∂m ≤ (K : ℝ))
    (n : ℕ) (hn : 0 < n) :
    m {p | 8 * (K : ℝ) * n ≤ ∑ i ∈ Finset.range n, L (S^[i] p)} ≤ 1/8 := by
  let c := fun p => ∑ i ∈ Finset.range n, L (S^[i] p)
  have hi (i : ℕ) : Integrable (fun p => L (S^[i] p)) m :=
    (hs.iterate i).integrable_comp_of_integrable hL
  have he (i : ℕ) : ∫ p, L (S^[i] p) ∂m = ∫ p, L p ∂m := by
    have hm : AEStronglyMeasurable L (m.map (S^[i])) := by
      rw [(hs.iterate i).map_eq]
      exact hL.aestronglyMeasurable
    rw [← integral_map (hs.iterate i).measurable.aemeasurable hm, (hs.iterate i).map_eq]
  have hv : ∫ p, c p ∂m ≤ (n : ℝ) * K := by
    unfold c
    rw [integral_finsetSum _ (fun i _ => hi i)]
    simp only [he, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg _)
  have hc : 0 ≤ᵐ[m] c := .of_forall fun p => Finset.sum_nonneg fun _ _ => hL0 _
  have hb := mul_meas_ge_le_integral_of_nonneg hc
    (integrable_finsetSum _ fun i _ => hi i) (8 * (K : ℝ) * n)
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness)).mp
  rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  apply le_of_mul_le_mul_left _ (show 0 < 8 * (K : ℝ) * n by positivity)
  exact (hb.trans hv).trans (by linarith)

private lemma large_of_cover (A B C D : Set Ω)
    (ha : m A ≤ 1/8) (hb : m B ≤ 1/8) (hc : m C ≤ 1/8)
    (h : univ ⊆ D ∪ (A ∪ B ∪ C)) : 1/2 < m D := by
  by_contra! hd
  have he := (measure_mono h).trans ((measure_union_le _ _).trans
    (add_le_add hd ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add ha hb)) hc))))
  rw [measure_univ] at he
  have he' := ENNReal.toReal_mono (by finiteness) he
  simp (disch := finiteness) only [ENNReal.toReal_add,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at he'
  norm_num at he'

end

variable {I X : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure I) [IsProbabilityMeasure ν] (T : I → X → X)

include ν in
theorem measurable_good (hT : ∀ i, MeasurePreserving (T i) μ μ)
    (Y L : X × (ℕ → I) → ℝ) (mY : Measurable Y) (mL : Measurable L)
    (d ε : ℝ) (K : ℕ) (F : Set X) (hF : MeasurableSet F) (n : ℕ) :
    MeasurableSet {p | ((∀ j ≤ n,
        |(∑ i ∈ Finset.range j, Y ((skew T)^[i] p)) - j*d| ≤ ε*n) ∧
      ∀ i < n, L ((skew T)^[i] p) ≤ ε*n) ∧
      (∑ i ∈ Finset.range n, L ((skew T)^[i] p)) ≤ 8*(K:ℝ)*n ∧
      ((skew T)^[n] p).1 ∈ F} := by
  have hs := (skew_preserving μ ν T hT).measurable
  have ms : Measurable (fun p => ∑ i ∈ Finset.range n, L ((skew T)^[i] p)) :=
    Finset.measurable_sum _ fun i _ => mL.comp (hs.iterate i)
  rw [ofPred_and]
  apply (measurable_test hs mY mL d ε n).inter
  rw [ofPred_and]
  exact (measurableSet_le ms measurable_const).inter ((measurable_fst.comp (hs.iterate n)) hF)

/-- Each of the three excluded events has probability at most one eighth. The
first one is excluded by Lemma 3, assumed here in the form `h3`. -/
theorem good (hT : ∀ i, MeasurePreserving (T i) μ μ)
    (Y L : X × (ℕ → I) → ℝ) (hL : Integrable L (law μ ν)) (d ε : ℝ)
    (h3 : ∀ᶠ n : ℕ in atTop, law μ ν {p | ¬ ((∀ j ≤ n,
        |(∑ i ∈ Finset.range j, Y ((skew T)^[i] p)) - j*d| ≤ ε*n) ∧
      ∀ i < n, L ((skew T)^[i] p) ≤ ε*n)} < 1/8)
    (hL0 : ∀ p, 0 ≤ L p) (K : ℕ) (hK : 0 < K) (hmean : ∫ p, L p ∂law μ ν ≤ (K:ℝ))
    (F : Set X) (hF : MeasurableSet F) (hlarge : μ Fᶜ < 1/8) :
    ∀ᶠ n : ℕ in atTop, 1/2 < law μ ν {p | ((∀ j ≤ n,
        |(∑ i ∈ Finset.range j, Y ((skew T)^[i] p)) - j*d| ≤ ε*n) ∧
      ∀ i < n, L ((skew T)^[i] p) ≤ ε*n) ∧
      (∑ i ∈ Finset.range n, L ((skew T)^[i] p)) ≤ 8*(K:ℝ)*n ∧
      ((skew T)^[n] p).1 ∈ F} := by
  have hs := skew_preserving μ ν T hT
  filter_upwards [h3, eventually_gt_atTop 0] with n ha hn
  have hb := cost_bound hs hL hL0 K hK hmean n hn
  have hc := (measurePreserving_fst.comp (hs.iterate n)).measure_preimage
    hF.compl.nullMeasurableSet
  refine large_of_cover _ _ _ _ ha.le hb (hc.le.trans hlarge.le) ?_
  intro p _
  by_cases ht : Test (skew T) Y L d ε n p
  · by_cases h : (∑ i ∈ Finset.range n, L ((skew T)^[i] p)) ≤ 8 * (K : ℝ) * n
    · by_cases hf : ((skew T)^[n] p).1 ∈ F
      · exact Or.inl ⟨ht, h, hf⟩
      · exact Or.inr (Or.inr hf)
    · exact Or.inr (Or.inl (Or.inr (le_of_not_ge h)))
  · exact Or.inr (Or.inl (Or.inl ht))

end LampSpeed.Walk
