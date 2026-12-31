import InvariantSampling.Sides
import InvariantSampling.Weights
import InvariantSampling.Variation

/-! Section 4. Borel probability rows, witnesses and their random averages. -/

open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section
namespace InvariantSampling

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω] {E : Setoid X}
  {μ : Measure Ω}

structure Rows (E : Setoid X) where
  p : ℕ → X → Measure X
  meas : ∀ j, Measurable (p j)
  prob : ∀ j x, IsProbabilityMeasure (p j x)
  supported : ∀ j x, ∀ᵐ z ∂p j x, E.r x z

attribute [instance] Rows.prob

def Witness (r : Rows E) : Prop :=
  ∀ x y, E.r x y → Tendsto (fun j => variation (r.p j x) (r.p j y)) atTop (𝓝 0)

def average (r : Rows E) (W : Scheme E μ) (k : ℕ) (ω : Ω) (x : X) : Measure X :=
  Measure.sum (fun j => ENNReal.ofReal (W.w k j ω x) • r.p j x)

instance average_prob (r : Rows E) (W : Scheme E μ) (k : ℕ) (ω : Ω) (x : X) :
    IsProbabilityMeasure (average r W k ω x) := by
  constructor
  simp only [average, Measure.sum_apply _ MeasurableSet.univ, smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => W.nonneg k j ω x) (W.total k ω x).summable,
    (W.total k ω x).tsum_eq, ENNReal.ofReal_one]

lemma ae_scale {p : Measure X} {P : X → Prop} (h : ∀ᵐ x ∂p, P x) (c : ℝ≥0∞) :
    ∀ᵐ x ∂c • p, P x := by
  rw [ae_iff] at *
  rw [smul_apply, h, smul_zero]

theorem average_supported (r : Rows E) (W : Scheme E μ) (k : ℕ) (ω : Ω) (x : X) :
    ∀ᵐ z ∂average r W k ω x, E.r x z :=
  Measure.ae_sum_iff.mpr fun j => ae_scale (r.supported j x) _

theorem average_measurable (r : Rows E) (W : Scheme E μ) (k : ℕ) (x : X) :
    Measurable fun ω => average r W k ω x := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [average, Measure.sum_apply _ hs, smul_apply, smul_eq_mul]
  refine Measurable.tsum fun j => ?_
  have hw : Measurable fun ω => W.w k j ω x :=
    (W.measurable k j).comp (measurable_id.prodMk measurable_const)
  exact hw.ennreal_ofReal.mul measurable_const

lemma average_mass (r : Rows E) (W : Scheme E μ) (k : ℕ) (ω : Ω) (x : X) (s : Set X) :
    HasSum (fun j => W.w k j ω x * (r.p j x).real s) ((average r W k ω x).real s) := by
  have hp (j : ℕ) : 0 ≤ W.w k j ω x * (r.p j x).real s :=
    mul_nonneg (W.nonneg _ _ _ _) measureReal_nonneg
  have hs := Summable.of_nonneg_of_le hp (fun j =>
    mul_le_of_le_one_right (W.nonneg k j ω x) measureReal_le_one) (W.total k ω x).summable
  convert hs.hasSum using 1
  rw [measureReal_def, average, Measure.sum_apply_of_countable,
    ← ENNReal.toReal_ofReal (tsum_nonneg hp), ENNReal.ofReal_tsum_of_nonneg hp hs]
  congr 1
  apply tsum_congr
  intro j
  rw [smul_apply, smul_eq_mul, ENNReal.ofReal_mul (W.nonneg _ _ _ _),
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

def defect (r : Rows E) (W : Scheme E μ) (k : ℕ) (ω : Ω) (x y : X) : ℝ :=
  variation (average r W k ω x) (average r W k ω y)

theorem measurable_defect [StandardBorelSpace X] (r : Rows E) (W : Scheme E μ)
    (k : ℕ) (x y : X) : Measurable fun ω => defect r W k ω x y :=
  measurable_variation (average_measurable r W k x) (average_measurable r W k y)

/-- A loss on the reals, used only on [0,2]. -/
structure Loss where
  Φ : ℝ → ℝ
  mono : Monotone Φ
  zero : Φ 0 = 0
  cont : ContinuousAt Φ 0
  pos : ∀ t, 0 < t → 0 < Φ t

def Succeeds (r : Rows E) (W : Scheme E μ) (L : Loss) : Prop :=
  ∀ x y, E.r x y → 0 < μ {ω | Summable fun k => L.Φ (defect r W k ω x y)}

end InvariantSampling
