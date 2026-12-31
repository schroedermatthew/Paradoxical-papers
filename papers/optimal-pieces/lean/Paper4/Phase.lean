import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Paper 4: zeros of trigonometric functions of degree one (Section 11.2)

For a vector `x` of space we look at the function `a ↦ x₀ cos a + x₁ sin a + x₂`. It has at most one zero with nonpositive
derivative up to multiples of `2π`. The paper calls it the phase of `x`. If the values of the function at many times with
bounded steps were each at least the sum of the earlier ones, then `x` would vanish.
-/

namespace Paper4

open Real Set Topology Filter

/-- The function `a ↦ x · (cos a, sin a, 1)`. -/
noncomputable def wave (x : EuclideanSpace ℝ (Fin 3)) (a : ℝ) : ℝ := x 0 * cos a + x 1 * sin a + x 2

/-- Its derivative `a ↦ x · (- sin a, cos a, 0)`. -/
noncomputable def dwave (x : EuclideanSpace ℝ (Fin 3)) (a : ℝ) : ℝ := -(x 0 * sin a) + x 1 * cos a

variable {x : EuclideanSpace ℝ (Fin 3)}

theorem hasDerivAt_wave (x : EuclideanSpace ℝ (Fin 3)) (a : ℝ) : HasDerivAt (wave x) (dwave x a) a := by
  have h := (((hasDerivAt_cos a).const_mul (x 0)).add ((hasDerivAt_sin a).const_mul (x 1))).add_const (x 2)
  refine h.congr_deriv ?_
  rw [dwave]
  ring

theorem continuous_wave (x : EuclideanSpace ℝ (Fin 3)) : Continuous (wave x) := by
  unfold wave
  fun_prop

theorem wave_shift (x : EuclideanSpace ℝ (Fin 3)) (a t : ℝ) :
    wave x (a + t) = x 2 + (wave x a - x 2) * cos t + dwave x a * sin t := by
  rw [wave, wave, dwave, cos_add, sin_add]
  ring

theorem dwave_shift (x : EuclideanSpace ℝ (Fin 3)) (a t : ℝ) :
    dwave x (a + t) = dwave x a * cos t - (wave x a - x 2) * sin t := by
  rw [dwave, wave, dwave, cos_add, sin_add]
  ring

theorem eq_zero_of_wave (h : wave x 0 = 0) (h' : wave x π = 0) (h'' : wave x (π / 2) = 0) : x = 0 := by
  simp only [wave, cos_zero, sin_zero, cos_pi, sin_pi, cos_pi_div_two, sin_pi_div_two, mul_one, mul_zero, add_zero, zero_add,
    mul_neg] at h h' h''
  have h2 : x 2 = 0 := by linarith
  ext i
  fin_cases i
  · change x 0 = 0
    linarith
  · change x 1 = 0
    linarith
  · exact h2

/-- **Two zeros have opposite slopes.** -/
theorem dwave_add {a b : ℝ} (ha : wave x a = 0) (hb : wave x b = 0) (hab : cos (b - a) ≠ 1) : dwave x a + dwave x b = 0 := by
  have h1 := wave_shift x a (b - a)
  have h2 := dwave_shift x a (b - a)
  rw [add_sub_cancel] at h1 h2
  rw [hb, ha] at h1
  rw [ha] at h2
  have h3 := sin_sq_add_cos_sq (b - a)
  have h4 : (dwave x a + dwave x b) * (1 - cos (b - a)) = 0 := by
    rw [h2]
    linear_combination (-sin (b - a)) * h1 - dwave x a * h3
  exact (mul_eq_zero.1 h4).resolve_right (sub_ne_zero.2 hab.symm)

/-- **The phase is unique.** -/
theorem phase_unique (hx : x ≠ 0) {a b : ℝ} (ha : wave x a = 0) (ha' : dwave x a ≤ 0) (hb : wave x b = 0) (hb' : dwave x b ≤ 0) :
    ∃ n : ℤ, b - a = n * (2 * π) := by
  by_contra hcon
  have hab : cos (b - a) ≠ 1 := fun h => by
    obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 h
    exact hcon ⟨n, hn.symm⟩
  have h1 := dwave_add ha hb hab
  have h2 : dwave x a = 0 := by linarith
  have h3 := wave_shift x a (b - a)
  rw [add_sub_cancel, hb, ha, h2] at h3
  have h4 : x 2 * (1 - cos (b - a)) = 0 := by linear_combination -h3
  have h5 : x 2 = 0 := (mul_eq_zero.1 h4).resolve_right (sub_ne_zero.2 hab.symm)
  have h6 : ∀ s, wave x s = 0 := fun s => by
    have h7 := wave_shift x a (s - a)
    rwa [add_sub_cancel, ha, h2, h5, sub_zero, zero_mul, zero_mul, add_zero, add_zero] at h7
  exact hx (eq_zero_of_wave (h6 _) (h6 _) (h6 _))

theorem cos_ne_one_of_lt {t : ℝ} (h0 : 0 < t) (h1 : t < 2 * π) : cos t ≠ 1 := fun h => by
  obtain ⟨n, hn⟩ := (cos_eq_one_iff _).1 h
  have hπ : 0 < 2 * π := by positivity
  rw [← hn] at h0 h1
  have h2 : (0 : ℝ) < n := by
    by_contra h3
    rw [not_lt] at h3
    nlinarith
  have h3 : (n : ℝ) < 1 := by
    by_contra h4
    rw [not_lt] at h4
    nlinarith
  have h4 : 0 < n := by exact_mod_cast h2
  have h5 : n < 1 := by exact_mod_cast h3
  omega

/-- After a positive value the next zero is a descending one. -/
theorem exists_descending_zero_of_pos {a b : ℝ} (hab : a ≤ b) (h0 : 0 < wave x a) (h1 : wave x b ≤ 0) :
    ∃ c ∈ Icc a b, wave x c = 0 ∧ dwave x c ≤ 0 := by
  have hcont := continuous_wave x
  -- the first time with a nonpositive value
  have hS : IsCompact (Icc a b ∩ {s | wave x s ≤ 0}) := isCompact_Icc.inter_right (isClosed_le hcont continuous_const)
  obtain ⟨c, ⟨hc, hc0⟩, hmin⟩ := hS.exists_isLeast ⟨b, right_mem_Icc.2 hab, h1⟩
  have hac : a < c := lt_of_le_of_ne hc.1 fun e => absurd hc0 (not_le.2 (e ▸ h0))
  have hev : ∀ᶠ s in 𝓝[<] c, 0 < wave x s := by
    filter_upwards [Ioo_mem_nhdsLT hac] with s hs
    by_contra h2
    exact absurd (hmin ⟨⟨hs.1.le, hs.2.le.trans hc.2⟩, not_lt.1 h2⟩) (not_le.2 hs.2)
  have h2 : 0 ≤ wave x c := ge_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hev.mono fun _ h => h.le)
  have h3 : wave x c = 0 := le_antisymm hc0 h2
  refine ⟨c, hc, h3, ?_⟩
  have h4 := (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_wave x c)).mono_left (nhdsLT_le_nhdsNE c)
  refine le_of_tendsto h4 ?_
  filter_upwards [hev, self_mem_nhdsWithin] with s hs hsc
  rw [slope_def_field, h3, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.2 (le_of_lt hsc))

/-- **A descending zero** lies between a nonnegative value and a later nonpositive one. Either the first value is such a zero, or the
function is positive somewhere in the interval, and then the next zero is descending. -/
theorem exists_descending_zero {a b : ℝ} (hab : a < b) (h0 : 0 ≤ wave x a) (h1 : wave x b ≤ 0) :
    ∃ c ∈ Icc a b, wave x c = 0 ∧ dwave x c ≤ 0 := by
  rcases h0.lt_or_eq with h0 | h0
  · exact exists_descending_zero_of_pos hab.le h0 h1
  by_cases h2 : dwave x a ≤ 0
  · exact ⟨a, left_mem_Icc.2 hab.le, h0.symm, h2⟩
  -- the function increases at `a`, so it is positive right after `a`
  have h3 := (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_wave x a)).mono_left (nhdsGT_le_nhdsNE a)
  obtain ⟨s, hs, hs'⟩ := ((h3.eventually_const_lt (not_le.1 h2)).and (Ioo_mem_nhdsGT hab)).exists
  rw [slope_def_field, ← h0, sub_zero] at hs
  have h4 : 0 < wave x s := (div_pos_iff_of_pos_right (sub_pos.2 hs'.1)).1 hs
  obtain ⟨c, hc, h5⟩ := exists_descending_zero_of_pos hs'.2.le h4 h1
  exact ⟨c, ⟨hs'.1.le.trans hc.1, hc.2⟩, h5⟩

section Interpolation

/-- **Interpolation at three times.** -/
theorem wave_interpolation (x : EuclideanSpace ℝ (Fin 3)) (a b c s : ℝ) :
    wave x s * (sin ((a - b) / 2) * sin ((a - c) / 2) * sin ((b - c) / 2)) =
      wave x a * (sin ((s - b) / 2) * sin ((s - c) / 2) * sin ((b - c) / 2)) -
        wave x b * (sin ((s - a) / 2) * sin ((s - c) / 2) * sin ((a - c) / 2)) +
        wave x c * (sin ((s - a) / 2) * sin ((s - b) / 2) * sin ((a - b) / 2)) := by
  have h1 : ∀ y, wave x y = x 0 * (cos (y / 2) ^ 2 - sin (y / 2) ^ 2) + x 1 * (2 * sin (y / 2) * cos (y / 2)) +
      x 2 * (cos (y / 2) ^ 2 + sin (y / 2) ^ 2) := fun y => by
    rw [cos_sq_add_sin_sq, ← cos_two_mul', ← sin_two_mul, mul_div_cancel₀ _ two_ne_zero, mul_one, wave]
  have h2 : ∀ y z : ℝ, sin ((y - z) / 2) = sin (y / 2) * cos (z / 2) - cos (y / 2) * sin (z / 2) := fun y z => by
    rw [sub_div, sin_sub]
  simp only [h1, h2]
  ring

theorem abs_sin_half_le (y z : ℝ) : |sin ((y - z) / 2)| ≤ |y - z| / 2 := by
  refine (abs_sin_le_abs).trans_eq ?_
  rw [abs_div, abs_two]

theorem le_abs_sin_half {y z : ℝ} (h : |y - z| ≤ 3) : |y - z| / 4 ≤ |sin ((y - z) / 2)| := by
  have key : ∀ t : ℝ, 0 ≤ t → t ≤ 3 → t / 4 ≤ sin (t / 2) := by
    intro t h0 h3
    have hπ := pi_gt_three
    have hπ4 := pi_le_four
    refine le_trans ?_ (mul_le_sin (x := t / 2) (by positivity) (by linarith))
    rw [div_mul_eq_mul_div, le_div_iff₀ pi_pos]
    nlinarith
  rcases le_total 0 (y - z) with h1 | h1
  · rw [abs_of_nonneg h1] at h ⊢
    exact (key _ h1 h).trans (le_abs_self _)
  · rw [abs_of_nonpos h1] at h ⊢
    have h2 := key _ (neg_nonneg.2 h1) h
    have h3 : sin (-(y - z) / 2) = -sin ((y - z) / 2) := by
      rw [← sin_neg]
      congr 1
      ring
    rw [h3] at h2
    exact h2.trans (neg_le_abs _)

/-- **No long runs.** The values at seventeen times with steps `γ` or `2γ` cannot each be at least the sum of the earlier ones. -/
theorem no_long_run {θ γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1 / 2) {n : ℕ → ℝ}
    (hn : ∀ j < 16, n (j + 1) = n j + 1 ∨ n (j + 1) = n j + 2)
    (hQ : ∀ j ≤ 16, ∑ i ∈ Finset.range j, |wave x (θ + γ * n i)| ≤ |wave x (θ + γ * n j)|) : x = 0 := by
  have hstep : ∀ i j : ℕ, i ≤ j → j ≤ 16 → (j - i : ℝ) ≤ n j - n i ∧ n j - n i ≤ 2 * (j - i : ℝ) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; simp
    | succ j hij ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (by omega)
      push_cast
      rcases hn j (by omega) with h3 | h3 <;> rw [h3] <;> constructor <;> linarith
  set Q : ℕ → ℝ := fun j => |wave x (θ + γ * n j)| with hQdef
  set M := Q 0 + Q 1 + Q 2 with hM
  have hM0 : 0 ≤ M := add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
  -- the sums double
  have hdouble : ∀ j, 3 ≤ j → j ≤ 16 → 2 ^ (j - 3) * M ≤ ∑ i ∈ Finset.range j, Q i := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp [hM]
    | succ j hj ih =>
      intro hj'
      have h1 := ih (by omega)
      have h2 := hQ j (by omega)
      rw [Finset.sum_range_succ, show j + 1 - 3 = j - 3 + 1 by omega, pow_succ]
      change ∑ i ∈ Finset.range j, Q i ≤ Q j at h2
      linarith
  have hlow : 2 ^ 13 * M ≤ Q 16 := (hdouble 16 (by norm_num) le_rfl).trans (hQ 16 le_rfl)
  -- the three nodes and the last time
  set a := θ + γ * n 0
  set b := θ + γ * n 1
  set c := θ + γ * n 2
  set s := θ + γ * n 16
  have hdiff : ∀ i j : ℕ, i < j → j ≤ 16 → γ ≤ |(θ + γ * n i) - (θ + γ * n j)| ∧
      |(θ + γ * n i) - (θ + γ * n j)| ≤ 2 * (j - i : ℝ) * γ := by
    intro i j hij hj
    obtain ⟨h1, h2⟩ := hstep i j hij.le hj
    have h3 : (1 : ℝ) ≤ j - i := by
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      linarith
    have h4 : |(θ + γ * n i) - (θ + γ * n j)| = γ * (n j - n i) := by
      rw [abs_sub_comm, abs_of_nonneg]
      · ring
      · nlinarith
    rw [h4]
    constructor <;> nlinarith
  have hsmall : ∀ i j : ℕ, i < j → j ≤ 2 → γ / 4 ≤ |sin (((θ + γ * n i) - (θ + γ * n j)) / 2)| := by
    intro i j hij hj
    obtain ⟨h1, h2⟩ := hdiff i j hij (by omega)
    have h3 : (j : ℝ) - i ≤ 2 := by
      have h4 : (j : ℝ) ≤ 2 := by exact_mod_cast hj
      have h5 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      linarith
    refine le_trans ?_ (le_abs_sin_half (h2.trans ?_))
    · linarith
    · nlinarith
  have hbig : ∀ i : ℕ, i ≤ 2 → |sin ((s - (θ + γ * n i)) / 2)| ≤ 16 * γ := by
    intro i hi
    obtain ⟨-, h2⟩ := hdiff i 16 (by omega) le_rfl
    refine (abs_sin_half_le _ _).trans ?_
    rw [abs_sub_comm] at h2
    have h3 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have h4 : 2 * (((16 : ℕ) : ℝ) - i) * γ ≤ 32 * γ := by
      push_cast
      nlinarith
    linarith
  have hab := hsmall 0 1 (by norm_num) (by norm_num)
  have hac := hsmall 0 2 (by norm_num) (by norm_num)
  have hbc := hsmall 1 2 (by norm_num) (by norm_num)
  have hsa := hbig 0 (by norm_num)
  have hsb := hbig 1 (by norm_num)
  have hsc := hbig 2 (by norm_num)
  -- compare with the interpolation formula
  have hint := wave_interpolation x a b c s
  set p := |sin ((a - b) / 2)|
  set q := |sin ((a - c) / 2)|
  set r := |sin ((b - c) / 2)|
  have hp : 0 < p := lt_of_lt_of_le (by positivity) hab
  have hq : 0 < q := lt_of_lt_of_le (by positivity) hac
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hbc
  have hprod : ∀ {u v : ℝ}, |u| ≤ 16 * γ → |v| ≤ 16 * γ → |u| * |v| ≤ 4096 * (γ / 4) * (γ / 4) := by
    intro u v hu hv
    calc |u| * |v| ≤ (16 * γ) * (16 * γ) := mul_le_mul hu hv (abs_nonneg _) (by positivity)
      _ = 4096 * (γ / 4) * (γ / 4) := by ring
  have hup : Q 16 * (p * q * r) ≤ 4096 * M * (p * q * r) := by
    have h1 : Q 16 * (p * q * r) = |wave x s * (sin ((a - b) / 2) * sin ((a - c) / 2) * sin ((b - c) / 2))| := by
      rw [abs_mul, abs_mul, abs_mul]
    rw [h1, hint]
    refine (abs_add_le _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
    have e1 := hprod hsb hsc
    have e2 := hprod hsa hsc
    have e3 := hprod hsa hsb
    have f1 : 4096 * (γ / 4) * (γ / 4) ≤ 4096 * (p * q) := by nlinarith [mul_le_mul hab hac (by positivity) hp.le]
    have f2 : 4096 * (γ / 4) * (γ / 4) ≤ 4096 * (p * r) := by nlinarith [mul_le_mul hab hbc (by positivity) hp.le]
    have f3 : 4096 * (γ / 4) * (γ / 4) ≤ 4096 * (q * r) := by nlinarith [mul_le_mul hac hbc (by positivity) hq.le]
    have g1 : Q 0 * (|sin ((s - b) / 2)| * |sin ((s - c) / 2)| * r) ≤ Q 0 * (4096 * (p * q) * r) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (e1.trans f1) hr.le) (abs_nonneg _)
    have g2 : Q 1 * (|sin ((s - a) / 2)| * |sin ((s - c) / 2)| * q) ≤ Q 1 * (4096 * (p * r) * q) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (e2.trans f2) hq.le) (abs_nonneg _)
    have g3 : Q 2 * (|sin ((s - a) / 2)| * |sin ((s - b) / 2)| * p) ≤ Q 2 * (4096 * (q * r) * p) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (e3.trans f3) hp.le) (abs_nonneg _)
    calc _ ≤ Q 0 * (4096 * (p * q) * r) + Q 1 * (4096 * (p * r) * q) + Q 2 * (4096 * (q * r) * p) :=
          add_le_add (add_le_add g1 g2) g3
      _ = 4096 * M * (p * q * r) := by
          rw [hM]
          ring
  have hM' : M = 0 := by
    have h1 := le_of_mul_le_mul_right hup (by positivity)
    norm_num at hlow
    linarith
  have hz : wave x a = 0 ∧ wave x b = 0 ∧ wave x c = 0 := by
    have q0 : 0 ≤ Q 0 := abs_nonneg _
    have q1 : 0 ≤ Q 1 := abs_nonneg _
    have q2 : 0 ≤ Q 2 := abs_nonneg _
    exact ⟨abs_eq_zero.1 (by linarith : Q 0 = 0), abs_eq_zero.1 (by linarith : Q 1 = 0), abs_eq_zero.1 (by linarith : Q 2 = 0)⟩
  have hall : ∀ y, wave x y = 0 := fun y => by
    have h1 := wave_interpolation x a b c y
    rw [hz.1, hz.2.1, hz.2.2, zero_mul, zero_mul, zero_mul, sub_zero, add_zero] at h1
    refine (mul_eq_zero.1 h1).resolve_right ?_
    exact mul_ne_zero (mul_ne_zero (abs_pos.1 hp) (abs_pos.1 hq)) (abs_pos.1 hr)
  exact eq_zero_of_wave (hall _) (hall _) (hall _)

end Interpolation

end Paper4
