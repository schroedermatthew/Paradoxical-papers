import InvariantSampling.Balance
import InvariantSampling.Averaging

/-! Section 5, formula (3). The same side of the split detects a difference
for the entire sequence and for all choices of weights on the two points. -/

open MeasureTheory Filter Set
noncomputable section
namespace InvariantSampling

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω] {E : Setoid X}
  {μ : Measure Ω} [MeasurableSingletonClass X] (a : Enumeration E) (d : Split E)
  (r : Rows E) (u : ℕ → X → ℕ) (hu : ∀ n, Measurable (u n))

def Split.fiber (d : Split E) (b : Bool) : Set X := {z | d.side z = b}

omit [MeasurableSingletonClass X] in
lemma Split.meas_fiber (d : Split E) (b : Bool) : MeasurableSet (d.fiber b) :=
  measurableSet_eq_fun d.measurable measurable_const

lemma balanced_half (j : ℕ) {x : X} (hx : Moves E x) (b : Bool) :
    ((balanced a d r).p j x).real (d.fiber b) = 1/2 := by
  rw [balanced_mass a d r j x (d.meas_fiber b)]
  have hp (c : Bool) : (r.p j x).real (d.pick c ⁻¹' d.fiber b) = if c = b then 1 else 0 := by
    have eq : d.pick c ⁻¹' d.fiber b =ᵐ[r.p j x] (if c = b then univ else ∅) := by
      filter_upwards [r.supported j x] with z hz
      have hit := d.hits c z ((moves_iff hz).mp hx)
      by_cases he : c = b
      · subst c
        simp [Split.fiber, hit]
      · simp [Split.fiber, hit, he]
    rw [measureReal_congr eq]
    split <;> simp
  rw [hp, hp]
  cases b <;> norm_num

lemma delayed_mass (j : ℕ) {x : X} (hx : Moves E x) (b : Bool) :
    ((delayed a d r u hu).p j x).real (d.fiber b) =
      (1 - coeff u j x) * (1/2) + coeff u j x * (if d.side x = b then 1 else 0) := by
  unfold delayed
  rw [blend_mass, balanced_half a d r j hx b]
  have h : ((points E).p j x).real (d.fiber b) = if d.side x = b then 1 else 0 := by
    change (Measure.dirac x).real _ = _
    rw [measureReal_def, Measure.dirac_apply' x (d.meas_fiber b)]
    by_cases he : d.side x = b <;> simp [indicator, Split.fiber, he]
  rw [h]

/-- The first inequality in (3). -/
lemma delayed_separation (j : ℕ) {x y : X} (hxy : E.r x y) (hs : d.side y ≠ d.side x) :
    coeff u j x + coeff u j y ≤
      variation ((delayed a d r u hu).p j x) ((delayed a d r u hu).p j y) := by
  have hx : Moves E x := ⟨y, hxy, fun h => hs (congrArg d.side h)⟩
  refine le_trans ?_ (test_le _ _ (d.meas_fiber (d.side x)))
  rw [delayed_mass a d r u hu j hx, delayed_mass a d r u hu j ((moves_iff hxy).mp hx)]
  simp only [hs, ↓reduceIte]
  linarith

def delayMean (W : Scheme E μ) (k : ℕ) (ω : Ω) (x : X) : ℝ :=
  ∑' j, W.w k j ω x * coeff u j x

omit [MeasurableSingletonClass X] in
lemma delay_summable (W : Scheme E μ) (k : ℕ) (ω : Ω) (x : X) :
    Summable fun j => W.w k j ω x * coeff u j x :=
  Summable.of_nonneg_of_le (fun j => mul_nonneg (W.nonneg _ _ _ _) (coeff_range u j x).1)
    (fun j => mul_le_of_le_one_right (W.nonneg _ _ _ _) (coeff_range u j x).2)
    (W.total k ω x).summable

lemma average_side (W : Scheme E μ) (k : ℕ) (ω : Ω) {x : X} (hx : Moves E x) (b : Bool) :
    (average (delayed a d r u hu) W k ω x).real (d.fiber b) =
    (1 - delayMean u W k ω x) * (1/2) +
      delayMean u W k ω x * (if d.side x = b then 1 else 0) := by
  have h : HasSum (fun j => W.w k j ω x * coeff u j x) (delayMean u W k ω x) :=
    (delay_summable u W k ω x).hasSum
  apply (average_mass _ _ _ _ _ _).unique
  refine ((((W.total k ω x).sub h).mul_right (1/2)).add
    (h.mul_right (if d.side x = b then 1 else 0))).congr_fun (fun j => ?_)
  rw [delayed_mass a d r u hu j hx]
  ring

/-- Both coefficients have the same sign in the mass difference. -/
lemma average_separation (W : Scheme E μ) (k : ℕ) (ω : Ω) {x y : X} (hxy : E.r x y)
    (hs : d.side y ≠ d.side x) :
    delayMean u W k ω x + delayMean u W k ω y ≤ defect (delayed a d r u hu) W k ω x y := by
  have hx : Moves E x := ⟨y, hxy, fun h => hs (congrArg d.side h)⟩
  unfold defect
  refine le_trans ?_ (test_le _ _ (d.meas_fiber (d.side x)))
  rw [average_side a d r u hu W k ω hx,
    average_side a d r u hu W k ω ((moves_iff hxy).mp hx)]
  simp only [hs, ↓reduceIte]
  linarith

omit [MeasurableSingletonClass X] in
lemma initial_mass_le (W : Scheme E μ) (n k : ℕ) (ω : Ω) (x : X) :
    (∑ j ∈ Finset.range (u n x), W.w k j ω x) / ((n : ℝ) + 1) ≤ delayMean u W k ω x := by
  rw [Finset.sum_div]
  refine le_trans (Finset.sum_le_sum fun j hj => ?_)
    ((delay_summable u W k ω x).sum_le_tsum (Finset.range (u n x))
      (fun j _ => mul_nonneg (W.nonneg _ _ _ _) (coeff_range u j x).1))
  simpa only [← mul_div_assoc, mul_one] using
    mul_le_mul_of_nonneg_left (coeff_ge u (Finset.mem_range.mp hj)) (W.nonneg k j ω x)

end InvariantSampling
