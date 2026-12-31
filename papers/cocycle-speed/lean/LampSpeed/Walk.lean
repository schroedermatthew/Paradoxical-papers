import LampSpeed.WalkErgodic
import LampSpeed.WalkMaximal

/-! Section 3, Lemma 3. Simultaneous control of the path of heights and
the largest length, with no boundedness assumptions on either observable. -/

open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section
namespace LampSpeed.Walk

section estimates
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {S : Ω → Ω}

/-- A negative drift gives one path-dependent bound valid at every time.
The original observable need only be integrable. -/
private lemma upper_bound (hs : Ergodic S μ) {f : Ω → ℝ} (hf : Integrable f μ)
    (b : ℝ) (hb : ∫ p, f p ∂μ < b) :
    ∀ᵐ p ∂μ, ∃ k : ℕ, ∀ j : ℕ,
      (∑ i ∈ Finset.range j, f (S^[i] p)) ≤ j * b + k := by
  let f' := hf.aemeasurable.mk f
  have mf : Measurable f' := hf.aemeasurable.measurable_mk
  have ef : f =ᵐ[μ] f' := hf.aemeasurable.ae_eq_mk
  have if' := hf.congr ef
  let g := fun p => f' p - b
  have neg : ∫ p, g p ∂μ < 0 := by
    unfold g
    rw [integral_sub if' (integrable_const b), ← integral_congr_ae ef]
    simpa using sub_neg.mpr hb
  have all : ∀ᵐ p ∂μ, ∀ i : ℕ, f (S^[i] p) = f' (S^[i] p) :=
    ae_all_iff.mpr fun i => (hs.toMeasurePreserving.iterate i).quasiMeasurePreserving.ae ef
  filter_upwards [all, bounded_of_integral_neg S g hs (mf.sub measurable_const)
    (if'.sub (integrable_const b)) neg] with p hp h
  obtain ⟨k,hk⟩ := h
  refine ⟨k, fun j => ?_⟩
  have hh := hk j
  simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hh
  simp only [hp]
  linarith

private lemma eventually_scale (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, c ≤ ε * n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (c / ε))]
    with n hn
  exact (div_le_iff₀' hε).mp hn

theorem max_path_ae (hs : Ergodic S μ) {f : Ω → ℝ} (hf : Integrable f μ)
    (d : ℝ) (hd : d = ∫ p, f p ∂μ) {ε : ℝ} (he : 0 < ε) :
    ∀ᵐ p ∂μ, ∀ᶠ n : ℕ in atTop, ∀ j ≤ n,
      |(∑ i ∈ Finset.range j, f (S^[i] p)) - j * d| ≤ ε * n := by
  have ht : ∫ p, (-f) p ∂μ < -d + ε/2 := by
    simp only [Pi.neg_apply, integral_neg, hd]
    exact lt_add_of_pos_right _ (half_pos he)
  filter_upwards [upper_bound hs hf (d + ε/2) (by linarith),
    upper_bound hs hf.neg (-d + ε/2) ht] with p hp hm
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hm
  filter_upwards [eventually_scale a (half_pos he), eventually_scale b (half_pos he)]
    with n han hbn
  intro j hj
  have hjn : (j : ℝ) * (ε/2) ≤ (n : ℝ) * (ε/2) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (half_pos he).le
  have hm' := hb j
  simp only [Pi.neg_apply, Finset.sum_neg_distrib] at hm'
  exact abs_le.mpr ⟨by linarith only [hm', hjn, hbn], by linarith only [ha j, hjn, han]⟩

/-- Consecutive partial sums of the length give individual lengths. -/
theorem max_step_ae (hs : Ergodic S μ) {L : Ω → ℝ} (hL : Integrable L μ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᵐ p ∂μ, ∀ᶠ n : ℕ in atTop, ∀ i < n, L (S^[i] p) ≤ ε * n := by
  let m := ∫ p, L p ∂μ
  filter_upwards [max_path_ae hs hL m rfl (half_pos (half_pos he))] with p hp
  filter_upwards [hp, eventually_scale m (half_pos he)] with n hn hm
  intro i hi
  have h₁ := (abs_le.mp (hn i hi.le)).1
  have h₂ := (abs_le.mp (hn (i+1) hi)).2
  rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one] at h₂
  linarith only [h₁, h₂, hm]

def Test (S : Ω → Ω) (Y L : Ω → ℝ) (d ε : ℝ) (n : ℕ) (p : Ω) : Prop :=
  (∀ j ≤ n, |(∑ i ∈ Finset.range j, Y (S^[i] p)) - j * d| ≤ ε*n) ∧
    ∀ i < n, L (S^[i] p) ≤ ε*n

lemma measurable_test (hs : Measurable S) {Y L : Ω → ℝ} (mY : Measurable Y)
    (mL : Measurable L) (d ε : ℝ) (n : ℕ) :
    MeasurableSet {p | Test S Y L d ε n p} := by
  have ms (j : ℕ) : Measurable (fun p => ∑ i ∈ Finset.range j, Y (S^[i] p)) :=
    Finset.measurable_sum _ fun i _ => mY.comp (hs.iterate i)
  unfold Test
  rw [ofPred_and]
  apply MeasurableSet.inter
  · simp only [ofPred_forall]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le (continuous_abs.measurable.comp ((ms j).sub measurable_const))
      measurable_const
  · simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_le (mL.comp (hs.iterate i)) measurable_const

private theorem small_bad {P : ℕ → Ω → Prop}
    (hm : ∀ n, MeasurableSet {p | P n p})
    (hp : ∀ᵐ p ∂μ, ∀ᶠ n in atTop, P n p) (δ : ℝ≥0∞) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, μ {p | ¬ P n p} < δ := by
  let B (n : ℕ) : Set Ω := {p | ∃ j ≥ n, ¬ P j p}
  have mb (n : ℕ) : MeasurableSet (B n) := by
    simp only [B, ofPred_exists]
    refine MeasurableSet.iUnion fun j => ?_
    by_cases h : j ≥ n
    · simp only [h, true_and]
      exact (hm j).compl
    · simp [h]
  have hm' : Antitone B := by
    intro i j hij p hp
    obtain ⟨l,hl,h⟩ := hp
    exact ⟨l, hij.trans hl, h⟩
  have he : μ (⋂ n, B n) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hp] with p h h'
    obtain ⟨n,hn⟩ := eventually_atTop.mp h
    obtain ⟨j,hj,hj'⟩ := mem_iInter.mp h' n
    exact hj' (hn j hj)
  have ht := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (mb n).nullMeasurableSet) hm' ⟨0, measure_ne_top _ _⟩
  rw [he] at ht
  filter_upwards [ht.eventually_lt_const hδ] with n hn
  exact lt_of_le_of_lt (measure_mono (t := B n) fun _ h => ⟨n, le_rfl, h⟩) hn

theorem path_test (hs : Ergodic S μ)
    (Y L : Ω → ℝ) (hY : Integrable Y μ) (hL : Integrable L μ)
    (d : ℝ) (hd : d = ∫ p, Y p ∂μ) (ε : ℝ) (hε : 0 < ε) (δ : ℝ≥0∞) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, μ {p | ¬ Test S Y L d ε n p} < δ := by
  let y := hY.aemeasurable.mk Y
  let l := hL.aemeasurable.mk L
  have eY : Y =ᵐ[μ] y := hY.aemeasurable.ae_eq_mk
  have eL : L =ᵐ[μ] l := hL.aemeasurable.ae_eq_mk
  have he : ∀ᵐ p ∂μ, ∀ᶠ n : ℕ in atTop, Test S y l d ε n p := by
    filter_upwards [max_path_ae hs (hY.congr eY) d (hd.trans (integral_congr_ae eY)) hε,
      max_step_ae hs (hL.congr eL) hε] with p hy hl
    exact hy.and hl
  have hy : ∀ᵐ p ∂μ, ∀ i : ℕ, Y (S^[i] p) = y (S^[i] p) :=
    ae_all_iff.mpr fun i => (hs.toMeasurePreserving.iterate i).quasiMeasurePreserving.ae eY
  have hl : ∀ᵐ p ∂μ, ∀ i : ℕ, L (S^[i] p) = l (S^[i] p) :=
    ae_all_iff.mpr fun i => (hs.toMeasurePreserving.iterate i).quasiMeasurePreserving.ae eL
  filter_upwards [small_bad (measurable_test hs.measurable
    hY.aemeasurable.measurable_mk hL.aemeasurable.measurable_mk d ε) he δ hδ] with n hn
  refine lt_of_le_of_lt (measure_mono_ae ?_) hn
  filter_upwards [hy, hl] with p hp hq
  change (¬Test S Y L d ε n p) → ¬Test S y l d ε n p
  simp only [Test, hp, hq, imp_self]

end estimates

variable {I X : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure I) [IsProbabilityMeasure ν] (T : I → X → X)

/-- Lemma 3. For every positive tolerance the probability of violating
either of the two bounds is eventually smaller than any positive δ. -/
theorem lemma3 (hν : ∀ i, ν {i} ≠ 0)
    (hT : ∀ i, MeasurePreserving (T i) μ μ) (herg : JointErgodic μ T)
    (Y L : X × (ℕ → I) → ℝ) (hY : Integrable Y (law μ ν)) (hL : Integrable L (law μ ν))
    (d : ℝ) (hd : d = ∫ p, Y p ∂law μ ν) (ε : ℝ) (hε : 0 < ε)
    (δ : ℝ≥0∞) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, law μ ν {p | ¬ ((∀ j ≤ n,
        |(∑ i ∈ Finset.range j, Y ((skew T)^[i] p)) - j*d| ≤ ε*n) ∧
      ∀ i < n, L ((skew T)^[i] p) ≤ ε*n)} < δ :=
  path_test (skew_ergodic μ ν T hν hT herg) Y L hY hL d hd ε hε δ hδ

end LampSpeed.Walk
