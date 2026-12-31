import LampSpeed.WalkHarmonic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! Section 3. A finite maximal inequality gives the pointwise ergodic
estimate used for the height. It suffices to bound the partial sums of
any observable with strictly negative mean from above, almost surely. -/

open MeasureTheory Filter Set Topology
noncomputable section
namespace LampSpeed.Walk

variable {Ω : Type} (S : Ω → Ω) (f : Ω → ℝ)

/-- Maximum of the empty sum and the first n partial sums from p. -/
def peak : ℕ → Ω → ℝ :=
  Nat.rec (fun _ => 0) fun _ prev p => max 0 (f p + prev (S p))

@[simp] lemma peak_zero (p : Ω) : peak S f 0 p = 0 := rfl

lemma peak_step (n : ℕ) (p : Ω) :
    peak S f (n+1) p = max 0 (f p + peak S f n (S p)) := rfl

lemma peak_nonneg (n : ℕ) (p : Ω) : 0 ≤ peak S f n p := by
  cases n with
  | zero => exact le_rfl
  | succ => exact le_max_left _ _

lemma peak_mono (p : Ω) : Monotone fun n => peak S f n p := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing p with
  | zero => exact peak_nonneg S f 1 p
  | succ n ih => exact max_le_max le_rfl (add_le_add le_rfl (ih (S p)))

lemma partial_le_peak (n : ℕ) (p : Ω) :
    ∑ i ∈ Finset.range n, f (S^[i] p) ≤ peak S f n p := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ', add_comm, peak_step]
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    exact le_max_of_le_right (add_le_add le_rfl (ih (S p)))

private def positive (n : ℕ) : Set Ω := {p | 0 < peak S f n p}

private lemma max_ineq (n : ℕ) (p : Ω) :
    peak S f n p - peak S f n (S p) ≤ (positive S f n).indicator f p := by
  by_cases h : p ∈ positive S f n
  · rw [indicator_of_mem h]
    change 0 < peak S f n p at h
    have hk := peak_mono S f p (Nat.le_succ n)
    change peak S f n p ≤ peak S f (n+1) p at hk
    rw [peak_step] at hk
    have hl := (le_max_iff.mp hk).resolve_left h.not_ge
    exact sub_le_iff_le_add.mpr hl
  · rw [indicator_of_notMem h]
    change ¬ 0 < peak S f n p at h
    exact sub_nonpos.mpr ((le_of_not_gt h).trans (peak_nonneg S f _ _))

private def unbounded : Set Ω := {p | ∀ k : ℕ, ∃ n, (k : ℝ) < peak S f n p}

private lemma to_real (p : Ω) (h : p ∈ unbounded S f) (c : ℝ) :
    ∃ n, c < peak S f n p := by
  obtain ⟨k, hk⟩ := exists_nat_gt c
  obtain ⟨n, hn⟩ := h k
  exact ⟨n, hk.trans hn⟩

private lemma unbounded_invariant : S ⁻¹' unbounded S f = unbounded S f := by
  ext p
  change S p ∈ unbounded S f ↔ p ∈ unbounded S f
  constructor
  · intro h k
    obtain ⟨n, hn⟩ := to_real S f _ h ((k : ℝ) - f p)
    refine ⟨n+1, ?_⟩
    rw [peak_step]
    exact lt_max_of_lt_right (by linarith)
  · intro h k
    obtain ⟨n, hn⟩ := to_real S f _ h (max 0 (f p + k))
    cases n with
    | zero => exact False.elim ((le_max_left _ _).not_gt hn)
    | succ n =>
      rw [peak_step] at hn
      have ha := (lt_max_iff.mp hn).resolve_left (le_max_left _ _).not_gt
      exact ⟨n, by linarith [le_max_right (0 : ℝ) (f p + k)]⟩

variable [MeasurableSpace Ω] {μ : Measure Ω}

lemma peak_measurable (hs : Measurable S) (hf : Measurable f) (n : ℕ) :
    Measurable (peak S f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact measurable_const.sup (hf.add (ih.comp hs))

lemma peak_integrable (hs : MeasurePreserving S μ μ) (hf : Integrable f μ) (n : ℕ) :
    Integrable (peak S f n) μ := by
  induction n with
  | zero => exact integrable_zero _ _ _
  | succ n ih =>
    exact (integrable_zero _ _ _).sup (hf.add (hs.integrable_comp_of_integrable ih))

private lemma integral_nonneg_on_positive (hs : MeasurePreserving S μ μ)
    (mf : Measurable f) (hf : Integrable f μ) (n : ℕ) :
    0 ≤ ∫ p, (positive S f n).indicator f p ∂μ := by
  have im := peak_integrable S f hs hf n
  have im' := hs.integrable_comp_of_integrable im
  have mm := peak_measurable S f hs.measurable mf n
  have he : MeasurableSet (positive S f n) := measurableSet_lt measurable_const mm
  have h := integral_mono (im.sub im') (hf.indicator he) (max_ineq S f n)
  simp only [Pi.sub_apply] at h
  rw [integral_sub im im'] at h
  simp only [Function.comp_apply, integral_preserved hs mm, sub_self] at h
  exact h

/-- The negative-drift form of the ergodic estimate. If the partial sums
were unbounded on a positive-measure set, ergodicity would make the sets
where the running maximum is positive increase to full measure. -/
theorem bounded_of_integral_neg (hs : Ergodic S μ)
    (mf : Measurable f) (hf : Integrable f μ) (hneg : ∫ p, f p ∂μ < 0) :
    ∀ᵐ p ∂μ, ∃ k : ℕ, ∀ n, ∑ i ∈ Finset.range n, f (S^[i] p) ≤ (k : ℝ) := by
  have mu : MeasurableSet (unbounded S f) := by
    unfold unbounded
    simp only [ofPred_forall, ofPred_exists]
    exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun n =>
      measurableSet_lt measurable_const (peak_measurable S f hs.measurable mf n)
  have hi := hs.toPreErgodic.ae_mem_or_ae_notMem mu.nullMeasurableSet
    (Eq.eventuallyEqSet (unbounded_invariant S f))
  rcases hi with hu | hb
  · have me (n : ℕ) : MeasurableSet (positive S f n) :=
      measurableSet_lt measurable_const (peak_measurable S f hs.measurable mf n)
    have ht : Tendsto (fun n => ∫ p, (positive S f n).indicator f p ∂μ)
        atTop (𝓝 (∫ p, f p ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun p => ‖f p‖)
        (fun n => (mf.indicator (me n)).aestronglyMeasurable) hf.norm ?_ ?_
      · exact fun _ => .of_forall fun _ => norm_indicator_le_norm_self _ _
      · filter_upwards [hu] with p hp
        obtain ⟨k, hk⟩ := to_real S f p hp 0
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop k] with n hn
        exact (indicator_of_mem (show p ∈ positive S f n from
          hk.trans_le (peak_mono S f p hn)) f).symm
    obtain ⟨n, hn⟩ := (ht.eventually_lt_const hneg).exists
    exact False.elim ((integral_nonneg_on_positive S f hs.toMeasurePreserving mf hf n).not_gt hn)
  · filter_upwards [hb] with p hp
    change ¬ ∀ k : ℕ, ∃ n, (k : ℝ) < peak S f n p at hp
    push Not at hp
    obtain ⟨k,hk⟩ := hp
    exact ⟨k, fun n => (partial_le_peak S f n p).trans (hk n)⟩

end LampSpeed.Walk
