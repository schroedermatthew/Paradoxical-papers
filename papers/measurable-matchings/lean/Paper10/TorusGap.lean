import Paper10.FreeForest
import Paper10.FreePart
import Paper10.Torus

/-!
# Paper 10: a spectral gap for the action on the torus (example)

For the action of the free group on the torus the four letters satisfy `|∑ ∫ f(s p) f(p)| ≤ (7 / 2) ∫ f²` for all square integrable functions with
integral zero (`torus_estimate`). In terms of the Fourier coefficients this is an inequality for functions on the nonzero points of `ℤ²`. For a
lattice point `(x, y)` compare the squares of the lengths of its four images with `x² + y²`. At most one of them is shorter, and at least two are
longer (`sum_wt_le`). The inequality between the arithmetic and the geometric mean with the weights `1 / 2`, `1` and `2` does the rest.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal ComplexConjugate

attribute [local instance] circleSpace circle_isAddHaar circle_isProbability

section Lattice

/-- The weight of an edge of the lattice graph. It depends on the change of the squared length. -/
noncomputable def wt (t : ℤ) : ℝ := if 0 < t then 1 / 2 else if t = 0 then 1 else 2

theorem wt_pos (t : ℤ) : 0 < wt t := by rw [wt]; split_ifs <;> norm_num

theorem wt_le (t : ℤ) : wt t ≤ 2 := by rw [wt]; split_ifs <;> norm_num

theorem wt_neg (t : ℤ) : wt (-t) = (wt t)⁻¹ := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [wt, wt, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num
  · simp [wt]
  · rw [wt, wt, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]; norm_num

theorem wt_zero : wt 0 = 1 := by simp [wt]

/-- The squared length. -/
def sq (v : Lat) : ℤ := v 0 ^ 2 + v 1 ^ 2

/-- **The four images of a nonzero lattice point.** -/
theorem sum_wt_le {v : Lat} (hv : v ≠ 0) : wt (sq (shearX v) - sq v) + wt (sq (shearX⁻¹ v) - sq v) + wt (sq (shearY v) - sq v) +
    wt (sq (shearY⁻¹ v) - sq v) ≤ 7 / 2 := by
  obtain ⟨x, hx⟩ : ∃ x, x = v 0 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = v 1 := ⟨_, rfl⟩
  have h0 : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h; exact hv (by ext i; fin_cases i; exacts [hx.symm.trans h.1, hy.symm.trans h.2])
  have e1 : sq (shearX v) - sq v = 4 * (y * (y + x)) := by
    change (v 0 + 2 * v 1) ^ 2 + v 1 ^ 2 - (v 0 ^ 2 + v 1 ^ 2) = _; rw [← hx, ← hy]; ring
  have e2 : sq (shearX⁻¹ v) - sq v = 4 * (y * (y - x)) := by
    change (v 0 - 2 * v 1) ^ 2 + v 1 ^ 2 - (v 0 ^ 2 + v 1 ^ 2) = _; rw [← hx, ← hy]; ring
  have e3 : sq (shearY v) - sq v = 4 * (x * (x + y)) := by
    change v 0 ^ 2 + (v 1 + 2 * v 0) ^ 2 - (v 0 ^ 2 + v 1 ^ 2) = _; rw [← hx, ← hy]; ring
  have e4 : sq (shearY⁻¹ v) - sq v = 4 * (x * (x - y)) := by
    change v 0 ^ 2 + (v 1 - 2 * v 0) ^ 2 - (v 0 ^ 2 + v 1 ^ 2) = _; rw [← hx, ← hy]; ring
  rw [e1, e2, e3, e4]
  -- for `|x| > |y|` the last two are positive, for `|x| < |y|` the first two
  have up : ∀ {t : ℤ}, 0 < t → wt (4 * t) = 1 / 2 := fun ht => by rw [wt, ite_eq_left (by omega)]
  have lev : ∀ {t : ℤ}, 0 ≤ t → wt (4 * t) ≤ 1 := fun {t} ht => by rw [wt]; split_ifs <;> first | (norm_num; done) | omega
  have two : ∀ {a b : ℤ}, (0 ≤ a ∧ 0 ≤ b) ∨ (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b) → wt (4 * a) + wt (4 * b) ≤ 5 / 2 := by
    rintro a b (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · linarith [lev h1, lev h2]
    · rw [up h1]; linarith [wt_le (4 * b)]
    · rw [up h2]; linarith [wt_le (4 * a)]
  have hsum : ∀ {a b : ℤ}, 0 ≤ a + b → (0 ≤ a ∧ 0 ≤ b) ∨ (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b) := fun h => by omega
  rcases lt_trichotomy (x ^ 2) (y ^ 2) with h | h | h
  · have h1 : 0 < y * (y + x) := by nlinarith [sq_nonneg (x + y)]
    have h2 : 0 < y * (y - x) := by nlinarith [sq_nonneg (x - y)]
    have h3 := two (hsum (a := x * (x + y)) (b := x * (x - y)) (by nlinarith [sq_nonneg x]))
    rw [up h1, up h2]; linarith
  · -- `|x| = |y|`
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with rfl | rfl
    · have h1 : x ≠ 0 := h0.elim id id
      have h2 : 0 < x * (x + x) := by nlinarith [sq_pos_of_ne_zero h1]
      simp only [up h2, sub_self, mul_zero, wt_zero]; norm_num
    · have h1 : y ≠ 0 := h0.elim (fun h => by simpa using h) id
      have h2 : 0 < y * (y - -y) := by nlinarith [sq_pos_of_ne_zero h1]
      have h3 : 0 < -y * (-y - y) := by nlinarith [sq_pos_of_ne_zero h1]
      simp only [up h2, up h3, add_neg_cancel, neg_add_cancel, mul_zero, wt_zero]; norm_num
  · have h1 : 0 < x * (x + y) := by nlinarith [sq_nonneg (x + y)]
    have h2 : 0 < x * (x - y) := by nlinarith [sq_nonneg (x - y)]
    have h3 := two (hsum (a := y * (y + x)) (b := y * (y - x)) (by nlinarith [sq_nonneg y]))
    rw [up h1, up h2]; linarith

variable {a : Lat → ℝ}

theorem summable_wt (ha : Summable fun n => a n ^ 2) (g : Lat ≃ₗ[ℤ] Lat) : Summable fun n => wt (sq (g n) - sq n) * a n ^ 2 := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (wt_pos _).le (sq_nonneg _)) (fun n => ?_) (ha.mul_left 2)
  exact mul_le_mul_of_nonneg_right (wt_le _) (sq_nonneg _)

/-- The weighted inequality for one automorphism. -/
theorem two_mul_tsum_le (ha : Summable fun n => a n ^ 2) (h0 : ∀ n, 0 ≤ a n) (g : Lat ≃ₗ[ℤ] Lat) :
    Summable (fun n => a n * a (g n)) ∧ 2 * ∑' n, a n * a (g n) ≤
      ∑' n, wt (sq (g n) - sq n) * a n ^ 2 + ∑' n, wt (sq (g⁻¹ n) - sq n) * a n ^ 2 := by
  have h1 : ∀ n, 2 * (a n * a (g n)) ≤ wt (sq (g n) - sq n) * a n ^ 2 + wt (sq (g⁻¹ (g n)) - sq (g n)) * a (g n) ^ 2 := fun n => by
    have h2 : sq (g⁻¹ (g n)) - sq (g n) = -(sq (g n) - sq n) := by
      rw [show g⁻¹ (g n) = n from g.symm_apply_apply n]; ring
    rw [h2, wt_neg]
    set w := wt (sq (g n) - sq n) with hw
    have hw0 : 0 < w := wt_pos _
    have h3 : 0 ≤ w⁻¹ * (w * a n - a (g n)) ^ 2 := by positivity
    have h4 : w⁻¹ * (w * a n - a (g n)) ^ 2 = w * a n ^ 2 - 2 * (a n * a (g n)) + w⁻¹ * a (g n) ^ 2 := by field_simp; ring
    linarith
  have h2 := summable_wt ha g
  have h3 : Summable fun n => wt (sq (g⁻¹ (g n)) - sq (g n)) * a (g n) ^ 2 := g.toEquiv.summable_iff.2 (summable_wt ha g⁻¹)
  have h4 : ∑' n, wt (sq (g⁻¹ (g n)) - sq (g n)) * a (g n) ^ 2 = ∑' n, wt (sq (g⁻¹ n) - sq n) * a n ^ 2 :=
    g.toEquiv.tsum_eq fun n => wt (sq (g⁻¹ n) - sq n) * a n ^ 2
  have h5 : Summable fun n => a n * a (g n) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (h0 _) (h0 _)) (fun n => ?_) (h2.add h3)
    linarith [h1 n, mul_nonneg (h0 n) (h0 (g n))]
  refine ⟨h5, ?_⟩
  rw [← h4, ← h2.tsum_add h3, ← tsum_mul_left]
  exact (h5.mul_left 2).tsum_le_tsum h1 (h2.add h3)

/-- **The inequality on the lattice.** -/
theorem lattice_estimate (ha : Summable fun n => a n ^ 2) (h0 : ∀ n, 0 ≤ a n) (h00 : a 0 = 0) :
    ∑' n, a n * a (shearX n) + ∑' n, a n * a (shearX⁻¹ n) + ∑' n, a n * a (shearY n) + ∑' n, a n * a (shearY⁻¹ n) ≤
      7 / 2 * ∑' n, a n ^ 2 := by
  have h1 := (two_mul_tsum_le ha h0 shearX).2
  have h2 := (two_mul_tsum_le ha h0 shearX⁻¹).2
  have h3 := (two_mul_tsum_le ha h0 shearY).2
  have h4 := (two_mul_tsum_le ha h0 shearY⁻¹).2
  rw [inv_inv] at h2 h4
  have s1 := summable_wt ha shearX
  have s2 := summable_wt ha shearX⁻¹
  have s3 := summable_wt ha shearY
  have s4 := summable_wt ha shearY⁻¹
  have h5 : ∑' n, wt (sq (shearX n) - sq n) * a n ^ 2 + ∑' n, wt (sq (shearX⁻¹ n) - sq n) * a n ^ 2 +
      ∑' n, wt (sq (shearY n) - sq n) * a n ^ 2 + ∑' n, wt (sq (shearY⁻¹ n) - sq n) * a n ^ 2 ≤ 7 / 2 * ∑' n, a n ^ 2 := by
    rw [← s1.tsum_add s2, ← (s1.add s2).tsum_add s3, ← ((s1.add s2).add s3).tsum_add s4, ← tsum_mul_left]
    refine (((s1.add s2).add s3).add s4).tsum_le_tsum (fun n => ?_) (ha.mul_left _)
    rw [← add_mul, ← add_mul, ← add_mul]
    by_cases hn : n = 0
    · rw [hn, h00]; simp
    · exact mul_le_mul_of_nonneg_right (sum_wt_le hn) (sq_nonneg _)
  linarith

end Lattice

section Fourier

open UnitAddTorus

/-- The Fourier coefficients of `p ↦ f (g p)`. -/
theorem coeff_smul (g : FreeGroup (Fin 2)) (f : Torus → ℂ) (n : Lat) :
    mFourierCoeff (fun p => f (g • p)) n = mFourierCoeff f (rho g n) := by
  let e : Torus ≃ᵐ Torus := ⟨MulAction.toPerm g, (continuous_smul_torus g).measurable, (continuous_smul_torus g⁻¹).measurable⟩
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun p => ?_))
    ((measurePreserving_torus g).integral_comp e.measurableEmbedding fun q => mFourier (-(rho g n)) q • f q)
  change mFourier (-n) p • f (g • p) = mFourier (-(rho g n)) (g • p) • f (g • p)
  rw [mFourier_eq, mFourier_eq, pair_smul_torus, ← map_neg, show (rho g)⁻¹ (rho g (-n)) = -n from (rho g).symm_apply_apply _]

/-- **The estimate for the action on the torus.** -/
theorem torus_estimate (f : Torus → ℝ) (hf : MemLp f 2 volume) (hf0 : ∫ p, f p = 0) :
    |∑ s ∈ letters (Fin 2), ∫ p, f (s • p) * f p| ≤ 7 / 2 * ∫ p, f p ^ 2 := by
  have hfg : ∀ g : FreeGroup (Fin 2), MemLp (fun p => (f (g • p) : ℂ)) 2 (volume : Measure Torus) := fun g =>
    (hf.comp_measurePreserving (measurePreserving_torus g)).ofReal
  have hfc : MemLp (fun p => (f p : ℂ)) 2 (volume : Measure Torus) := hf.ofReal
  let c : Lat → ℂ := mFourierCoeff fun p => (f p : ℂ)
  have hc : ∀ n, mFourierCoeff hfc.toLp n = c n := fun n =>
    integral_congr_ae (hfc.coeFn_toLp.mono fun p hp => by simp only [hp])
  have hcg : ∀ g n, mFourierCoeff (hfg g).toLp n = c (rho g n) := fun g n =>
    Eq.trans (integral_congr_ae ((hfg g).coeFn_toLp.mono fun p hp => by simp only [hp])) (coeff_smul g (fun p => (f p : ℂ)) n)
  -- Parseval's identity for the norm and for the inner products
  have h1 : HasSum (fun n => ‖c n‖ ^ 2) (∫ p, f p ^ 2) := by
    have h2 := hasSum_sq_mFourierCoeff hfc.toLp
    simp only [hc] at h2
    rwa [integral_congr_ae (g := fun p => f p ^ 2) (hfc.coeFn_toLp.mono fun p hp => by
      simp only [hp, Complex.norm_real, Real.norm_eq_abs, sq_abs])] at h2
  have h3 : ∀ g, HasSum (fun n => conj (c n) * c (rho g n)) ((∫ p, f (g • p) * f p : ℝ) : ℂ) := fun g => by
    have h2 := hasSum_prod_mFourierCoeff hfc.toLp (hfg g).toLp
    simp only [hc, hcg] at h2
    rwa [integral_congr_ae (g := fun p => ((f (g • p) * f p : ℝ) : ℂ)) (by
      filter_upwards [hfc.coeFn_toLp, (hfg g).coeFn_toLp] with p hp hp'
      rw [hp, hp', Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]), integral_complex_ofReal] at h2
  have h0 : c 0 = 0 := by
    change ∫ p, mFourier (-0) p • (f p : ℂ) = 0
    rw [integral_congr_ae (g := fun p => (f p : ℂ)) (Filter.Eventually.of_forall fun p => by simp [mFourier_zero]), integral_complex_ofReal, hf0,
      Complex.ofReal_zero]
  have h4 : ∀ g, |∫ p, f (g • p) * f p| ≤ ∑' n, ‖c n‖ * ‖c (rho g n)‖ := fun g => by
    have h5 := (two_mul_tsum_le h1.summable (fun n => norm_nonneg (c n)) (rho g)).1
    have h6 : ∀ n, ‖conj (c n) * c (rho g n)‖ = ‖c n‖ * ‖c (rho g n)‖ := fun n => by rw [norm_mul, RCLike.norm_conj]
    calc |∫ p, f (g • p) * f p| = ‖((∫ p, f (g • p) * f p : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖∑' n, conj (c n) * c (rho g n)‖ := by rw [(h3 g).tsum_eq]
      _ ≤ ∑' n, ‖conj (c n) * c (rho g n)‖ := norm_tsum_le_tsum_norm (by simp only [h6]; exact h5)
      _ = _ := tsum_congr h6
  have h5 := lattice_estimate h1.summable (fun n => norm_nonneg (c n)) (by rw [h0, norm_zero])
  rw [h1.tsum_eq] at h5
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ h5)
  -- the four letters
  rw [letters, Finset.sum_image fun _ _ _ _ h => mk_injective h, Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool, Fintype.sum_bool,
    ← add_assoc]
  have e1 : rho (FreeGroup.mk [((0 : Fin 2), true)]) = shearX := by simp [rho]
  have e2 : rho (FreeGroup.mk [((0 : Fin 2), false)]) = shearX⁻¹ := by simp [rho]
  have e3 : rho (FreeGroup.mk [((1 : Fin 2), true)]) = shearY := by simp [rho]
  have e4 : rho (FreeGroup.mk [((1 : Fin 2), false)]) = shearY⁻¹ := by simp [rho]
  have h6 := h4 (FreeGroup.mk [((0 : Fin 2), true)])
  have h7 := h4 (FreeGroup.mk [((0 : Fin 2), false)])
  have h8 := h4 (FreeGroup.mk [((1 : Fin 2), true)])
  have h9 := h4 (FreeGroup.mk [((1 : Fin 2), false)])
  rw [e1] at h6; rw [e2] at h7; rw [e3] at h8; rw [e4] at h9
  linarith

end Fourier

/-- Haar measure on the torus. -/
noncomputable def torusMeasure : Measure Torus := volume

instance : IsProbabilityMeasure torusMeasure := inferInstanceAs (IsProbabilityMeasure (volume : Measure Torus))

theorem torusMeasure_singleton (p : Torus) : torusMeasure {p} = 0 := by
  have h1 : (Set.univ.pi fun i => ({p i} : Set UnitAddCircle)) = {p} := Set.univ_pi_singleton p
  rw [← h1]
  change (Measure.pi fun _ : Fin 2 => (volume : Measure UnitAddCircle)) _ = 0
  rw [Measure.pi_pi, Fin.prod_univ_two, measure_singleton, zero_mul]

theorem measurePreserving_torusMeasure (g : FreeGroup (Fin 2)) : MeasurePreserving (fun p : Torus => g • p) torusMeasure torusMeasure :=
  measurePreserving_torus g

theorem torusMeasure_free : torusMeasure (freePoints (FreeGroup (Fin 2)) Torus)ᶜ = 0 := measure_not_free

theorem torusMeasure_estimate (f : Torus → ℝ) (hf : MemLp f 2 torusMeasure) (hf0 : ∫ p, f p ∂torusMeasure = 0) :
    |∑ s ∈ letters (Fin 2), ∫ p, f (s • p) * f p ∂torusMeasure| ≤ 7 / 2 * ∫ p, f p ^ 2 ∂torusMeasure := torus_estimate f hf hf0

end Paper10
