import LampSpeed.WalkShift
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.Tactic.Ring

/-! The conditional probability of a skew-invariant event is harmonic.
The square calculation in Lemma 3 makes it invariant under every
positive-probability step, hence constant under joint ergodicity. -/

open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace LampSpeed.Walk

variable {I X : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure I) [IsProbabilityMeasure ν] (T : I → X → X)

def JointErgodic : Prop :=
  ∀ s : Set X, MeasurableSet s → (∀ i, T i ⁻¹' s =ᵐ[μ] s) → μ s = 0 ∨ μ sᶜ = 0

def slice (A : Set (X × (ℕ → I))) (x : X) := Prod.mk x ⁻¹' A
def chance (A : Set (X × (ℕ → I))) (x : X) : ℝ := (iid ν).real (slice A x)

omit [Fintype I] [MeasurableSingletonClass I] in
lemma slice_measurable {A : Set (X × (ℕ → I))} (hA : MeasurableSet A) (x : X) :
    MeasurableSet (slice A x) := measurable_prodMk_left hA

omit [Fintype I] [MeasurableSingletonClass I] in
lemma chance_measurable {A : Set (X × (ℕ → I))} (hA : MeasurableSet A) :
    Measurable (chance ν A) :=
  (measurable_measure_prodMk_left (ν := iid ν) hA).ennreal_toReal

lemma harmonic {A : Set (X × (ℕ → I))} (hA : MeasurableSet A)
    (h : skew T ⁻¹' A = A) (x : X) :
    chance ν A x = ∑ i, ν.real {i} * chance ν A (T i x) := by
  let B : Set (I × (ℕ → I)) := {p | (T p.1 x, p.2) ∈ A}
  have hb : MeasurableSet B := by
    have mt : Measurable (fun i => T i x) := measurable_of_finite _
    exact ((mt.comp measurable_fst).prodMk measurable_snd) hA
  have he : slice A x = (fun w => (w 0, tail w)) ⁻¹' B := by
    exact congrArg (fun A => Prod.mk x ⁻¹' A) h.symm
  unfold chance
  rw [measureReal_def, he, (split_preserving ν).measure_preimage hb.nullMeasurableSet,
    Measure.prod_apply hb, lintegral_fintype, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun i _ => by rw [ENNReal.toReal_mul, mul_comm]; rfl
  · exact fun _ _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
private lemma weighted_variance (w f : I → ℝ) (c : ℝ)
    (hw : ∑ i, w i = 1) (hf : c = ∑ i, w i * f i) :
    ∑ i, w i * (f i - c)^2 = (∑ i, w i * (f i)^2) - c^2 := by
  calc
    _ = ∑ i, (w i * (f i)^2 - 2*c*(w i * f i) + c^2*w i) := by
      apply Finset.sum_congr rfl; intros; ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hw, ← hf]
      ring

lemma integral_preserved {Y : Type} [MeasurableSpace Y] {m : Measure Y}
    {f : Y → ℝ} {g : Y → Y} (hg : MeasurePreserving g m m) (hf : Measurable f) :
    ∫ x, f (g x) ∂m = ∫ x, f x ∂m := by
  rw [← integral_map hg.measurable.aemeasurable hf.aestronglyMeasurable, hg.map_eq]

private lemma harmonic_fixed (hν : ∀ i, ν {i} ≠ 0)
    (hT : ∀ i, MeasurePreserving (T i) μ μ) (f : X → ℝ) (mf : Measurable f)
    (b : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (h : ∀ x, f x = ∑ i, ν.real {i} * f (T i x)) (i : I) :
    ∀ᵐ x ∂μ, f (T i x) = f x := by
  have hw : ∑ j, ν.real {j} = 1 := by
    simp
  let F := fun x => f x ^ 2
  have mF : Measurable F := mf.pow_const 2
  have hF : Integrable F μ :=
    Integrable.of_bound mF.aestronglyMeasurable 1 (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (b x).1 (b x).2)
  let G (j : I) (x : X) := ν.real {j} * F (T j x)
  have hG (j : I) : Integrable (G j) μ :=
    ((hT j).integrable_comp_of_integrable hF).const_mul _
  let V (x : X) := (∑ j, G j x) - F x
  have hV : Integrable V μ := (integrable_finsetSum _ (fun j _ => hG j)).sub hF
  have ev (x : X) : ∑ j, ν.real {j} * (f (T j x) - f x)^2 = V x :=
    weighted_variance _ _ _ hw (h x)
  have nn (x : X) (j : I) : 0 ≤ ν.real {j} * (f (T j x) - f x)^2 :=
    mul_nonneg measureReal_nonneg (sq_nonneg _)
  have hz : ∫ x, V x ∂μ = 0 := by
    unfold V
    rw [integral_sub (integrable_finsetSum _ (fun j _ => hG j)) hF,
      integral_finsetSum _ (fun j _ => hG j)]
    have e (j : I) : ∫ x, G j x ∂μ = ν.real {j} * ∫ x, F x ∂μ := by
      unfold G
      rw [integral_const_mul, integral_preserved (hT j) mF]
    simp_rw [e]
    rw [← Finset.sum_mul, hw, one_mul, sub_self]
  have nnV : 0 ≤ V := fun x => (Finset.sum_nonneg fun j _ => nn x j).trans_eq (ev x)
  filter_upwards [(integral_eq_zero_iff_of_nonneg nnV hV).mp hz] with x hx
  have he := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => nn x j).mp
    ((ev x).trans hx) i (Finset.mem_univ _)
  have hi : ν.real {i} ≠ 0 := mt (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (hν i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left hi))

lemma chance_constant (hν : ∀ i, ν {i} ≠ 0)
    (hT : ∀ i, MeasurePreserving (T i) μ μ) (herg : JointErgodic μ T)
    {A : Set (X × (ℕ → I))} (hA : MeasurableSet A) (h : skew T ⁻¹' A = A) :
    ∃ c : ℝ≥0∞, ∀ᵐ x ∂μ, iid ν (slice A x) = c := by
  have hf := harmonic_fixed μ ν T hν hT (chance ν A) (chance_measurable ν hA)
    (fun _ => ⟨measureReal_nonneg, measureReal_le_one⟩) (harmonic ν T hA h)
  obtain ⟨c, hc⟩ : ∃ c, chance ν A =ᵐ[μ] Function.const X c := by
    apply exists_eventuallyEq_const_of_forall_separating MeasurableSet
    intro s hs
    have hi (i : I) : T i ⁻¹' (chance ν A ⁻¹' s) =ᵐ[μ] (chance ν A ⁻¹' s) := by
      filter_upwards [hf i] with x hx
      exact iff_of_eq (congrArg (fun r => r ∈ s) hx)
    rcases herg _ (chance_measurable ν hA hs) hi with hn | hn
    · exact Or.inr (measure_eq_zero_iff_ae_notMem.mp hn)
    · exact Or.inl (ae_iff.mpr hn)
  refine ⟨ENNReal.ofReal c, ?_⟩
  filter_upwards [hc] with x hx
  change (iid ν).real (slice A x) = c at hx
  rw [← hx, ofReal_measureReal (measure_ne_top _ _)]

end LampSpeed.Walk
