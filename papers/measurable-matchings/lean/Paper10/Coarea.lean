import Paper10.PropThree
import Paper10.Signless
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Paper 10: the estimate for the signless Laplacian (first part of Proposition 12)

Suppose that `μ(I) ≤ c μ(N(I))` for all Borel independent sets `I`. For `t > 0` let `L_t` be the set where `f > √t` and `R_t` the set where
`f < - √t`. The measure `β(t)` of the directed edges from each of the two sets that do not reach the other one is at least
`(1 - c) μ(L_t ∪ R_t)`. Integrating over `t` and applying the Cauchy–Schwarz inequality gives `⟨Q f, f⟩ ≥ (1 - c)² / (2 d) ‖f‖²`.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} {G : SimpleGraph X} {d : ℕ} {c : ℝ}

/-- The expansion of independent sets: `μ(I) ≤ c μ(N(I))` for all Borel sets `I` without edges between their points. -/
def IndependentExpansion (μ : Measure X) (G : SimpleGraph X) (c : ℝ) : Prop :=
  ∀ I, MeasurableSet I → (∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y) → μ.real I ≤ c * μ.real {y | ∃ x ∈ I, G.Adj x y}

section Pointwise

/-- The pairs `(a, b)` of values for which a directed edge contributes to `β(t)`. -/
def Contributes (t a b : ℝ) : Prop := (0 < a ∧ t < a ^ 2 ∧ ¬(b < 0 ∧ t < b ^ 2)) ∨ (a < 0 ∧ t < a ^ 2 ∧ ¬(0 < b ∧ t < b ^ 2))

/-- The length of time for which a directed edge contributes. -/
noncomputable def duration (a b : ℝ) : ℝ := if 0 ≤ a * b then a ^ 2 else max (a ^ 2 - b ^ 2) 0

theorem duration_nonneg (a b : ℝ) : 0 ≤ duration a b := by
  rw [duration]; split_ifs
  · exact sq_nonneg a
  · exact le_max_right _ _

/-- **Exact duration in Proposition 12.** For equal signs the interval begins at zero.
For opposite signs it begins at the square of the second endpoint. -/
theorem volume_contributes (a b : ℝ) : volume {t : ℝ | t ∈ Ioi 0 ∧ Contributes t a b} = ENNReal.ofReal (duration a b) := by
  rw [duration]
  split_ifs with h
  · have he : {t : ℝ | t ∈ Ioi 0 ∧ Contributes t a b} = Ioo 0 (a ^ 2) := by
      ext t
      refine ⟨fun ⟨h1,h2⟩ => ⟨h1, h2.elim (fun h => h.2.1) (fun h => h.2.1)⟩, ?_⟩
      rintro ⟨ht,ha⟩
      refine ⟨ht, ?_⟩
      rcases lt_trichotomy 0 a with hp | h0 | hn
      · exact .inl ⟨hp, ha, fun hb => (mul_neg_of_pos_of_neg hp hb.1).not_ge h⟩
      · rw [← h0] at ha
        nlinarith
      · exact .inr ⟨hn, ha, fun hb => (mul_neg_of_neg_of_pos hn hb.1).not_ge h⟩
    rw [he, Real.volume_Ioo, sub_zero]
  · rw [not_le] at h
    have he : {t : ℝ | t ∈ Ioi 0 ∧ Contributes t a b} = Ico (b ^ 2) (a ^ 2) := by
      ext t
      constructor
      · rintro ⟨_, ⟨h3,h4,h5⟩ | ⟨h3,h4,h5⟩⟩
        · exact ⟨not_lt.1 fun h6 => h5 ⟨by nlinarith, h6⟩, h4⟩
        · exact ⟨not_lt.1 fun h6 => h5 ⟨by nlinarith, h6⟩, h4⟩
      · rintro ⟨hb,ha⟩
        have hb0 : b ≠ 0 := fun eq => by rw [eq,mul_zero] at h; exact h.false
        refine ⟨(sq_pos_of_ne_zero hb0).trans_le hb, ?_⟩
        rcases mul_neg_iff.mp h with hp | hn
        · exact .inl ⟨hp.1, ha, fun h' => hb.not_gt h'.2⟩
        · exact .inr ⟨hn.1, ha, fun h' => hb.not_gt h'.2⟩
    rw [he, Real.volume_Ico]
    rcases le_total 0 (a ^ 2 - b ^ 2) with h0 | h0
    · rw [max_eq_left h0]
    · rw [max_eq_right h0, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h0]

/-- The joint contribution of the two directions is at most `|a + b| (|a| + |b|)`. -/
theorem duration_add_le (a b : ℝ) : duration a b + duration b a ≤ |a + b| * (|a| + |b|) := by
  rw [duration, duration, mul_comm b a]
  split_ifs with h
  · -- the same sign
    have h1 : |a + b| = |a| + |b| := abs_add_eq_add_abs_iff a b |>.2 (by
      rcases mul_nonneg_iff.1 h with h2 | h2
      · exact .inl h2
      · exact .inr h2)
    rw [h1, ← sq_abs a, ← sq_abs b]
    nlinarith [mul_nonneg (abs_nonneg a) (abs_nonneg b)]
  · -- different signs
    have h1 : max (a ^ 2 - b ^ 2) 0 + max (b ^ 2 - a ^ 2) 0 = |a ^ 2 - b ^ 2| := by
      rcases le_total (a ^ 2) (b ^ 2) with h2 | h2
      · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring
    rw [h1, show a ^ 2 - b ^ 2 = (a + b) * (a - b) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_sub a b) (abs_nonneg _)

end Pointwise

variable [MeasurableEq X] {f : X → ℝ}

/-- The set `L_t` where `f > √t`. -/
def upper (f : X → ℝ) (t : ℝ) : Set X := {x | 0 < f x ∧ t < f x ^ 2}

/-- The set `R_t` where `f < - √t`. -/
def lower (f : X → ℝ) (t : ℝ) : Set X := {x | f x < 0 ∧ t < f x ^ 2}

omit [MeasurableEq X] in
theorem measurableSet_upper (hf : Measurable f) (t : ℝ) : MeasurableSet (upper f t) := by
  have h : upper f t = {x | 0 < f x} ∩ {x | t < f x ^ 2} := by ext x; exact Iff.rfl
  rw [h]
  exact (measurableSet_lt measurable_const hf).inter (measurableSet_lt measurable_const (hf.pow_const 2))

omit [MeasurableEq X] in
theorem measurableSet_lower (hf : Measurable f) (t : ℝ) : MeasurableSet (lower f t) := by
  have h : lower f t = {x | f x < 0} ∩ {x | t < f x ^ 2} := by ext x; exact Iff.rfl
  rw [h]
  exact (measurableSet_lt hf measurable_const).inter (measurableSet_lt measurable_const (hf.pow_const 2))

/-- One of the two sets. The points of `A` whose neighbors all lie in `B` form an independent set, and each of the other points of `A` has a
directed edge that does not reach `B`. -/
theorem measure_le_of_independent [IsFiniteMeasure μ] (hG : R.IsGraph G) (hc : 0 ≤ c) (hI : IndependentExpansion μ G c) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) : μ A ≤ ENNReal.ofReal c * μ B + cut μ G A Bᶜ := by
  let I : Set X := {x | x ∈ A ∧ ∀ y, R.r x y → G.Adj x y → y ∈ B}
  have hIm : MeasurableSet I := (hA.mem.and (R.measurable_forall measurable_id (hG.measurable.imp (hB.mem.comp measurable_snd)))).setOf
  have hIB : ∀ x ∈ I, ∀ y, G.Adj x y → y ∈ B := fun x hx y e => hx.2 y (hG.rel e) e
  have h1 : μ I ≤ ENNReal.ofReal c * μ B := by
    have h2 := hI I hIm fun x hx y hy e => Set.disjoint_left.1 hAB hy.1 (hIB x hx y e)
    have h3 : μ.real {y | ∃ x ∈ I, G.Adj x y} ≤ μ.real B := measureReal_mono fun y ⟨x, hx, e⟩ => hIB x hx y e
    have h4 : μ.real I ≤ c * μ.real B := h2.trans (mul_le_mul_of_nonneg_left h3 hc)
    rw [measureReal_def, measureReal_def] at h4
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ I)]
    refine (ENNReal.ofReal_le_ofReal h4).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal (measure_ne_top μ B)]
  have h2 : μ (A \ I) ≤ cut μ G A Bᶜ := by
    rw [cut, ← setLIntegral_one]
    refine (setLIntegral_mono' (hA.diff hIm) fun x hx => ?_).trans (lintegral_mono_set sdiff_subset)
    have h3 : ∃ y, G.Adj x y ∧ y ∉ B := by
      by_contra! h; exact hx.2 ⟨hx.1, fun y _ e => h y e⟩
    obtain ⟨y, e, hy⟩ := h3
    have : (1 : ℕ∞) ≤ (G.neighborSet x ∩ Bᶜ).encard := one_le_encard_iff_nonempty.2 ⟨y, e, hy⟩
    exact_mod_cast ENat.toENNReal_le.2 this
  calc μ A ≤ μ (I ∪ A \ I) := measure_mono fun x hx => by by_cases h : x ∈ I; exacts [.inl h, .inr ⟨hx, h⟩]
    _ ≤ μ I + μ (A \ I) := measure_union_le _ _
    _ ≤ _ := add_le_add h1 h2

/-- **The estimate for `β(t)`.** -/
theorem measure_levels_le [IsFiniteMeasure μ] (hG : R.IsGraph G) (hreg : ∀ x, deg G x = d) (hc : 0 ≤ c) (hI : IndependentExpansion μ G c)
    (hf : Measurable f) {t : ℝ} (ht : 0 < t) :
    μ {x | t < f x ^ 2} ≤ ENNReal.ofReal c * μ {x | t < f x ^ 2} + edgeMeasure hG {e | Contributes t (f e.1) (f e.2)} := by
  have hL := measurableSet_upper hf t
  have hR := measurableSet_lower hf t
  have hd : Disjoint (upper f t) (lower f t) := Set.disjoint_left.2 fun x h1 h2 => lt_asymm h1.1 h2.1
  have h1 : {x | t < f x ^ 2} = upper f t ∪ lower f t := by
    ext x
    constructor
    · intro (h : t < f x ^ 2)
      rcases lt_trichotomy (f x) 0 with h2 | h2 | h2
      · exact .inr ⟨h2, h⟩
      · rw [h2] at h; norm_num at h; linarith
      · exact .inl ⟨h2, h⟩
    · rintro (h | h) <;> exact h.2
  have hprod : ∀ {B C : Set X}, MeasurableSet B → MeasurableSet C → edgeMeasure hG (B ×ˢ C) = cut μ G B C := by
    intro B C hB hC
    have := isFiniteKernel_nb hG fun x => (hreg x).le
    rw [edgeMeasure, Measure.compProd_apply_prod hB hC, cut]
    refine lintegral_congr fun x => ?_
    rw [nbKernel_apply, Measure.restrict_apply hC, inter_comm, Measure.count_apply ((hG.finite x).measurableSet.inter hC)]
  have h2 : {e : X × X | Contributes t (f e.1) (f e.2)} = upper f t ×ˢ (lower f t)ᶜ ∪ lower f t ×ˢ (upper f t)ᶜ := by
    ext ⟨x, y⟩
    simp only [Contributes, upper, lower, mem_union, mem_prod, mem_compl_iff, mem_ofPred_eq, and_assoc]
  have h3 : Disjoint (upper f t ×ˢ (lower f t)ᶜ) (lower f t ×ˢ (upper f t)ᶜ) :=
    Set.disjoint_left.2 fun e h h' => Set.disjoint_left.1 hd h.1 h'.1
  rw [h2, measure_union h3 (hR.prod hL.compl), hprod hL hR.compl, hprod hR hL.compl, h1, measure_union hd hR]
  calc μ (upper f t) + μ (lower f t)
      ≤ (ENNReal.ofReal c * μ (lower f t) + cut μ G (upper f t) (lower f t)ᶜ) +
        (ENNReal.ofReal c * μ (upper f t) + cut μ G (lower f t) (upper f t)ᶜ) :=
        add_le_add (measure_le_of_independent hG hc hI hL hR hd) (measure_le_of_independent hG hc hI hR hL hd.symm)
    _ = _ := by rw [mul_add]; ring

/-- Integrating over `t`. -/
theorem norm_le_duration [IsFiniteMeasure μ] (hG : R.IsGraph G) (hreg : ∀ x, deg G x = d) (hc : 0 ≤ c) (hI : IndependentExpansion μ G c)
    (hf : Measurable f) : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ ≤ ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ +
      ∫⁻ e, ENNReal.ofReal (duration (f e.1) (f e.2)) ∂edgeMeasure hG := by
  have := isFiniteKernel_nb hG fun x => (hreg x).le
  have hν : IsFiniteMeasure (edgeMeasure hG) := by rw [edgeMeasure]; infer_instance
  have h1 : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ = ∫⁻ t in Ioi 0, μ {x | t < f x ^ 2} :=
    lintegral_eq_lintegral_meas_lt μ (Filter.Eventually.of_forall fun x => sq_nonneg _) (hf.pow_const 2).aemeasurable
  have hanti : Antitone fun t : ℝ => μ {x | t < f x ^ 2} := fun s t hst =>
    measure_mono fun x (hx : t < f x ^ 2) => show s < f x ^ 2 from lt_of_le_of_lt hst hx
  -- the set of the pairs of a time and an edge that contributes
  let S : Set (ℝ × (X × X)) := {q | Contributes q.1 (f q.2.1) (f q.2.2)}
  have hS : MeasurableSet S := by
    have h1 : Measurable fun q : ℝ × (X × X) => f q.2.1 := hf.comp (measurable_fst.comp measurable_snd)
    have h2 : Measurable fun q : ℝ × (X × X) => f q.2.2 := hf.comp (measurable_snd.comp measurable_snd)
    have h0 : Measurable fun _ : ℝ × (X × X) => (0 : ℝ) := measurable_const
    have k1 := measurableSet_lt h0 h1
    have k2 := measurableSet_lt h1 h0
    have k3 := measurableSet_lt h0 h2
    have k4 := measurableSet_lt h2 h0
    have k5 := measurableSet_lt measurable_fst (h1.pow_const 2)
    have k6 := measurableSet_lt measurable_fst (h2.pow_const 2)
    exact (k1.inter (k5.inter (k4.inter k6).compl)).union (k2.inter (k5.inter (k3.inter k6).compl))
  have h2 : ∫⁻ t in Ioi 0, edgeMeasure hG {e | Contributes t (f e.1) (f e.2)} ≤
      ∫⁻ e, ENNReal.ofReal (duration (f e.1) (f e.2)) ∂edgeMeasure hG := by
    have h3 := Measure.prod_apply (μ := (volume : Measure ℝ).restrict (Ioi 0)) (ν := edgeMeasure hG) hS
    have h4 := Measure.prod_apply_symm (μ := (volume : Measure ℝ).restrict (Ioi 0)) (ν := edgeMeasure hG) hS
    refine (h3.symm.trans h4).le.trans (lintegral_mono fun e => ?_)
    refine le_trans (le_of_eq ?_) (volume_contributes (f e.1) (f e.2)).le
    rw [Measure.restrict_apply (measurable_prodMk_right hS), inter_comm]
    rfl
  rw [h1, ← lintegral_const_mul _ hanti.measurable]
  refine le_trans ?_ (add_le_add le_rfl h2)
  rw [← lintegral_add_left (hanti.measurable.const_mul _)]
  exact setLIntegral_mono' measurableSet_Ioi fun t ht => measure_levels_le hG hreg hc hI hf ht

end Paper10
