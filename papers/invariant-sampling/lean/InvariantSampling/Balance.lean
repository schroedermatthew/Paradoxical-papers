import InvariantSampling.Rows
import InvariantSampling.Delay
import InvariantSampling.Atoms

/-! Section 5. Push the given probability rows onto both sides and perturb
them by a point mass at the base point, keeping support and convergence. -/

open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace InvariantSampling

variable {X : Type} [MeasurableSpace X] {E : Setoid X}

def push [MeasurableSingletonClass X] (a : Enumeration E) (r : Rows E)
    (f : X → X) (mf : Measurable f) (hf : ∀ z, E.r z (f z)) : Rows E where
  p j x := (r.p j x).map f
  meas j := (Measure.measurable_map _ mf).comp (r.meas j)
  prob j x := ⟨by rw [Measure.map_apply mf MeasurableSet.univ, preimage_univ, measure_univ]⟩
  supported j x := by
    apply (ae_map_iff mf.aemeasurable (a.countable_class x).measurableSet).mpr
    exact (r.supported j x).mono fun z hz => E.trans hz (hf z)

def blend (r s : Rows E) (t : ℕ → X → ℝ) (mt : ∀ j, Measurable (t j))
    (ht : ∀ j x, t j x ∈ Icc (0 : ℝ) 1) : Rows E where
  p j x := ENNReal.ofReal (1 - t j x) • r.p j x + ENNReal.ofReal (t j x) • s.p j x
  meas j := by
    refine Measure.measurable_of_measurable_coe _ fun U hU => ?_
    simp only [add_apply, smul_apply, smul_eq_mul]
    exact (((measurable_const.sub (mt j)).ennreal_ofReal).mul
      ((Measure.measurable_coe hU).comp (r.meas j))).add
      ((mt j).ennreal_ofReal.mul ((Measure.measurable_coe hU).comp (s.meas j)))
  prob j x := by
    constructor
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (ht j x).2) (ht j x).1, sub_add_cancel,
      ENNReal.ofReal_one]
  supported j x := ae_add_measure_iff.mpr
    ⟨ae_scale (r.supported j x) _, ae_scale (s.supported j x) _⟩

lemma blend_mass (r s : Rows E) (t : ℕ → X → ℝ) (mt : ∀ j, Measurable (t j))
    (ht : ∀ j x, t j x ∈ Icc (0 : ℝ) 1) (j : ℕ) (x : X) (U : Set X) :
    ((blend r s t mt ht).p j x).real U =
    (1 - t j x) * (r.p j x).real U + t j x * (s.p j x).real U := by
  change (ENNReal.ofReal (1 - t j x) • r.p j x + ENNReal.ofReal (t j x) • s.p j x).real U = _
  have hf (c : ℝ) (p : Rows E) : (ENNReal.ofReal c • p.p j x) U ≠ ∞ := by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [measureReal_add_apply (hf _ _) (hf _ _), measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (ht j x).1, ENNReal.toReal_ofReal (sub_nonneg.mpr (ht j x).2)]

variable [MeasurableSingletonClass X] (a : Enumeration E) (d : Split E) (r : Rows E)

def points (E : Setoid X) : Rows E where
  p _ x := Measure.dirac x
  meas _ := Measure.measurable_dirac
  prob _ _ := inferInstance
  supported _ x := by simp

def balanced : Rows E :=
  blend (push a r _ (d.measPick false) (d.related false))
    (push a r _ (d.measPick true) (d.related true))
    (fun _ _ => 1/2) (fun _ => measurable_const) (by intro j x; constructor <;> norm_num)

lemma balanced_mass (j : ℕ) (x : X) {U : Set X} (hU : MeasurableSet U) :
    ((balanced a d r).p j x).real U =
    (1 - 1/2) * (r.p j x).real (d.pick false ⁻¹' U) +
    1/2 * (r.p j x).real (d.pick true ⁻¹' U) := by
  unfold balanced
  rw [blend_mass]
  simp only [push, measureReal_def, Measure.map_apply (d.measPick _) hU]

lemma balanced_contracts (j : ℕ) (x y : X) :
    variation ((balanced a d r).p j x) ((balanced a d r).p j y) ≤
    variation (r.p j x) (r.p j y) := by
  apply variation_le
  intro U hU
  rw [balanced_mass a d r j x hU, balanced_mass a d r j y hU]
  linarith [test_le (r.p j x) (r.p j y) (d.measPick false hU),
    test_le (r.p j x) (r.p j y) (d.measPick true hU)]

variable (u : ℕ → X → ℕ)

def delayed (hu : ∀ n, Measurable (u n)) : Rows E :=
  blend (balanced a d r) (points E) (coeff u) (coeff_measurable u hu) (coeff_range u)

lemma delayed_bound (hu : ∀ n, Measurable (u n)) (j : ℕ) (x y : X) :
    variation ((delayed a d r u hu).p j x) ((delayed a d r u hu).p j y) ≤
      variation (r.p j x) (r.p j y) + 2 * coeff u j x + 2 * coeff u j y := by
  refine variation_le fun U hU => ?_
  unfold delayed
  rw [blend_mass, blend_mass]
  have aux (z : X) (s : Rows E) : 0 ≤ coeff u j z * (s.p j z).real U ∧
      coeff u j z * (s.p j z).real U ≤ coeff u j z :=
    ⟨mul_nonneg (coeff_range u j z).1 measureReal_nonneg,
      mul_le_of_le_one_right (coeff_range u j z).1 measureReal_le_one⟩
  linarith only [(aux x (points E)).2, (aux y (points E)).1, (aux x (balanced a d r)).1,
    (aux y (balanced a d r)).2, (test_le ((balanced a d r).p j x)
      ((balanced a d r).p j y) hU).trans (balanced_contracts a d r j x y)]

theorem delayed_witness (hu : ∀ n, Measurable (u n)) (hr : Witness r) :
    Witness (delayed a d r u hu) := by
  intro x y hxy
  have ht := ((hr x y hxy).add ((coeff_tendsto u x).const_mul 2)).add
    ((coeff_tendsto u y).const_mul 2)
  simp only [mul_zero, add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun j => (variation_range _ _).1) (fun j => delayed_bound a d r u hu j x y)

end InvariantSampling
