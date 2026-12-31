import LampSpeed.Transport
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Section 5. An integrable change of height arising from a measurable
change of origin has zero mean. The origin need not have a finite moment. -/

open MeasureTheory Filter Topology
noncomputable section
namespace LampSpeed.Phase

def clip (n : ℕ) (a : ℝ) : ℝ := max (-(n:ℝ)) (min (n:ℝ) a)

lemma clip_bound (n : ℕ) (a : ℝ) : ‖clip n a‖ ≤ (n:ℝ) := by
  rw [Real.norm_eq_abs,abs_le,clip]
  exact ⟨le_max_left _ _,max_le (by linarith [(Nat.cast_nonneg (α := ℝ) n)]) (min_le_left _ _)⟩

lemma clip_sub (n : ℕ) (a b : ℝ) : ‖clip n a - clip n b‖ ≤ ‖a - b‖ := by
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_le_iff]
  have le (x y : ℝ) : clip n x - clip n y ≤ |x-y| := by
    apply (max_sub_max_le_max _ _ _ _).trans
    apply max_le
    · rw [sub_self]
      exact abs_nonneg _
    have h := le_abs_self (x-y)
    have h' := abs_nonneg (x-y)
    simp only [min_def]
    split_ifs <;> linarith
  exact ⟨le a b,by rw [abs_sub_comm]; exact le b a⟩

lemma clip_stable (a : ℝ) : ∀ᶠ n in atTop, clip n a = a := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |a|)] with n hn
  have h := abs_le.mp hn
  rw [clip,min_eq_right h.2,max_eq_right h.1]

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : X → X} {f : X → ℝ}

theorem mean_coboundary (hT : MeasurePreserving T μ μ) (hf : AEMeasurable f μ)
    (hi : Integrable (fun x => f (T x) - f x) μ) :
    (∫ x, f (T x) - f x ∂μ) = 0 := by
  let F (n : ℕ) : X → ℝ := clip n ∘ f
  have hF (n : ℕ) : Integrable (F n) μ := by
    have hc : Continuous (clip n) := by unfold clip; fun_prop
    exact (integrable_const (n:ℝ)).mono' (hc.measurable.comp_aemeasurable hf).aestronglyMeasurable
      (Eventually.of_forall fun x => clip_bound n (f x))
  let D (n : ℕ) (x : X) := F n (T x) - F n x
  have hzero (n : ℕ) : (∫ x, D n x ∂μ) = 0 := by
    unfold D
    have hiT : Integrable (fun x => F n (T x)) μ := hT.integrable_comp_of_integrable (hF n)
    rw [integral_sub hiT (hF n),
      integral_preserved hT (hF n),sub_self]
  have hd : Tendsto (fun n => ∫ x, D n x ∂μ) atTop (𝓝 (∫ x, f (T x) - f x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖f (T x) - f x‖) _ hi.norm
    · exact fun n => Eventually.of_forall fun x => clip_sub n _ _
    · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [clip_stable (f (T x)),clip_stable (f x)] with n h k
      simp only [D,F,Function.comp_apply,h,k]
    · exact fun n => ((hT.integrable_comp_of_integrable (hF n)).sub (hF n)).1
  simp_rw [hzero] at hd
  exact tendsto_nhds_unique hd tendsto_const_nhds

theorem mean_after_change (hT : MeasurePreserving T μ μ) (hf : AEMeasurable f μ)
    {a : ℝ} {Y : X → ℝ} (hy : Integrable Y μ)
    (he : ∀ᵐ x ∂μ, Y x = a + f (T x) - f x) : (∫ x, Y x ∂μ) = a := by
  have he' : (fun x => Y x - a) =ᵐ[μ] (fun x => f (T x) - f x) := by
    filter_upwards [he] with x hx
    rw [hx]
    ring
  have hi : Integrable (fun x => Y x - a) μ := hy.sub (integrable_const a)
  have h := (integral_congr_ae he').trans (mean_coboundary hT hf (hi.congr he'))
  rw [integral_sub hy (integrable_const _),integral_const] at h
  simpa using sub_eq_zero.mp h

end LampSpeed.Phase
