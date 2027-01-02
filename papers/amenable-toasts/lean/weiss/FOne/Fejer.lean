/- Changed on 1 January 2027 for Lean 4.37.1 and Mathlib v4.37.1. The README of this folder lists the changes. -/
import FOne.Base
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Counting cosines above a small threshold

For 0 < |x| ≤ 1 the sign is x times the inverse square root of 1 - (1 - x²).
We truncate the binomial series after n terms and prove the error bound
`(1 - x²)^n` by differentiation. At `x = ±cos u`, the resulting odd polynomial
and the even error bound can both be estimated from the given cosine moments.

The key is to differentiate `sin (j * u) * sin u ^ (2 * r)`. Taking j = 1
gives the odd summands. Taking j = 2 gives a recurrence for the even moments.
The absolute values of the Fourier coefficients before differentiation sum
to at most one by the three-term identity in `wave_step`.
-/

set_option autoImplicit false
noncomputable section

namespace FOne
namespace Fejer

open Real Finset

/-- The normalized central binomial coefficients, given by their recurrence. -/
private def coeff : ℕ → ℝ
  | 0 => 1
  | n + 1 => (2 * (n : ℝ) + 1) / (2 * n + 2) * coeff n

private lemma coeff_step (n : ℕ) :
    (2 * (n : ℝ) + 2) * coeff (n + 1) = (2 * n + 1) * coeff n := by
  rw [coeff, ← mul_assoc, mul_div_cancel₀ _ (by positivity)]

private lemma coeff_nonneg (n : ℕ) : 0 ≤ coeff n := by
  induction n with
  | zero => simp [coeff]
  | succ n ih => rw [coeff]; positivity

private lemma coeff_sq (n : ℕ) : ((n : ℝ) + 1) * coeff n ^ 2 ≤ 1 := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    rw [coeff, Nat.cast_succ, mul_pow, ← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg (coeff n))) ih
    field_simp
    linarith

private lemma coeff_le_one (n : ℕ) : coeff n ≤ 1 := by
  nlinarith only [coeff_sq n, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (coeff n)),
    sq_nonneg (coeff n - 1)]

/-- Odd approximant with n terms. -/
private def approxSign : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, x => approxSign n x + coeff n * (x * (1 - x ^ 2) ^ n)

private lemma approx_neg (n : ℕ) (x : ℝ) : approxSign n (-x) = -approxSign n x := by
  induction n with
  | zero => simp [approxSign]
  | succ n ih => rw [approxSign, approxSign, ih, neg_sq]; ring

private lemma approx_zero (n : ℕ) : approxSign n 0 = 0 := by
  have h := approx_neg n 0
  rw [neg_zero] at h
  linarith

private lemma approx_one (n : ℕ) : approxSign (n + 1) 1 = 1 := by
  induction n with
  | zero => simp [approxSign, coeff]
  | succ n ih => rw [approxSign, ih]; simp

private lemma approx_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (approxSign (n + 1)) ((2 * (n : ℝ) + 1) * coeff n * (1 - x ^ 2) ^ n) x := by
  induction n with
  | zero => simpa [approxSign, coeff] using hasDerivAt_id' x
  | succ n ih =>
    have hd := (((hasDerivAt_id' x).fun_pow 2).const_sub 1).fun_pow (n + 1)
    have h := ih.fun_add (((hasDerivAt_id' x).fun_mul hd).const_mul (coeff (n + 1)))
    rw [← coeff_step] at h
    convert h using 1 <;> try rfl
    simp only [Nat.cast_succ, Nat.add_sub_cancel, Nat.reduceSub, pow_one,
      pow_succ (1 - x ^ 2) n]
    ring

private lemma inc {a b : ℝ} {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hab : a ≤ b) (h : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) : f a ≤ f b := by
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope f f' hab
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  have hp := h x hx
  rw [he, le_div_iff₀ (sub_pos.mpr hab)] at hp
  linarith

/-- On [0, 1] each nonempty truncation increases to 1. Adding the error term gives a
function which increases up to `coeff (n + 1)` and decreases thereafter, so
it is bounded below by its common value at the endpoints. -/
private lemma approx_bounds (n : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    1 - (1 - x ^ 2) ^ n ≤ approxSign n x ∧ approxSign n x ≤ 1 := by
  cases n with
  | zero => simp [approxSign]
  | succ n =>
    have hw (t : ℝ) (hl : 0 ≤ t) (hr : t ≤ 1) : 0 ≤ (1 - t ^ 2) ^ n :=
      pow_nonneg (by nlinarith) _
    let f := fun t => approxSign (n + 1) t + (1 - t ^ 2) ^ (n + 1)
    have hd (t : ℝ) : HasDerivAt f
        ((2 * (n : ℝ) + 2) * (coeff (n + 1) - t) * (1 - t ^ 2) ^ n) t := by
      have h := (approx_deriv n t).fun_add
        ((((hasDerivAt_id' t).fun_pow 2).const_sub 1).fun_pow (n + 1))
      rw [← coeff_step] at h
      convert h using 1
      simp only [Nat.cast_succ, Nat.add_sub_cancel, Nat.reduceSub, pow_one]
      ring
    constructor
    · suffices h : 1 ≤ f x by unfold f at h; linarith
      rcases le_total x (coeff (n + 1)) with hx | hx
      · have h := inc hd h0 fun t ht =>
          mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (ht.2.le.trans hx)))
            (hw t ht.1.le (ht.2.le.trans h1))
        simpa [f, approx_zero] using h
      · have h := inc (fun t => (hd t).fun_neg) h1 fun t ht =>
          neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by positivity)
              (sub_nonpos.mpr (hx.trans ht.1.le))) (hw t (h0.trans ht.1.le) ht.2.le))
        simpa [f, approx_one] using h
    · have h := inc (approx_deriv n) h1 fun t ht =>
        mul_nonneg (mul_nonneg (by positivity) (coeff_nonneg n))
          (hw t (h0.trans ht.1.le) ht.2.le)
      rwa [approx_one] at h

/-- On the transition interval [0, t], Bernoulli's inequality bounds the even
power below by 1/2, including at the excluded endpoint t. -/
private lemma pointwise (n : ℕ) {x t : ℝ} (hx : |x| ≤ 1) (ht : 0 ≤ t)
    (hnt : (n : ℝ) * t ^ 2 ≤ 1 / 2) :
    1 + approxSign n x ≤ 2 * ind (t < x) + 4 * (1 - x ^ 2) ^ n := by
  obtain ⟨hm, hp⟩ := abs_le.mp hx
  have hw : 0 ≤ 1 - x ^ 2 := by nlinarith
  rcases le_total x 0 with h | h
  · have hb := (approx_bounds n (neg_nonneg.mpr h) (by linarith : -x ≤ 1)).1
    rw [approx_neg, neg_sq] at hb
    rw [ind, if_neg (not_lt.mpr (h.trans ht))]
    linarith [pow_nonneg hw n]
  · have hb := (approx_bounds n h hp).2
    by_cases htx : t < x
    · rw [ind, if_pos htx]
      linarith [pow_nonneg hw n]
    · rw [ind, if_neg htx, sub_eq_add_neg]
      have hsq := (sq_le_sq₀ h ht).mpr (le_of_not_gt htx)
      have hpow := one_add_mul_le_pow (by linarith : -2 ≤ -(x ^ 2)) n
      linarith [mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) n)]

variable {m : ℕ} (a : Fin m → Prop) (u : Fin m → ℝ)

private def sample (f : ℝ → ℝ) : ℝ := ∑ i, ind (a i) * f (u i)

private lemma sample_add (f g : ℝ → ℝ) :
    sample a u (fun x => f x + g x) = sample a u f + sample a u g := by
  simp only [sample, mul_add, sum_add_distrib]

private lemma sample_sub (f g : ℝ → ℝ) :
    sample a u (fun x => f x - g x) = sample a u f - sample a u g := by
  simp only [sample, mul_sub, sum_sub_distrib]

private lemma sample_mul (c : ℝ) (f : ℝ → ℝ) :
    sample a u (fun x => c * f x) = c * sample a u f := by
  unfold sample
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- A sine wave times an even power of sine. Its derivative is a cosine polynomial. -/
private def wave (n : ℕ) (j : ℤ) (x : ℝ) := sin ((j : ℝ) * x) * sin x ^ (2 * n)

private lemma wave_diff (n : ℕ) (j : ℤ) (x : ℝ) : DifferentiableAt ℝ (wave n j) x :=
  (((hasDerivAt_id' x).const_mul (j : ℝ)).sin.fun_mul
    ((Real.hasDerivAt_sin x).fun_pow (2 * n))).differentiableAt

private lemma wave_step (n : ℕ) (j : ℤ) :
    wave (n + 1) j = fun x =>
      (1 / 2 : ℝ) * wave n j x - (1 / 4 : ℝ) * (wave n (j - 2) x + wave n (j + 2) x) := by
  funext x
  unfold wave
  rw [Nat.mul_add, Nat.mul_one, pow_add, Real.sin_sq_eq_half_sub,
    Int.cast_sub, Int.cast_add, Int.cast_ofNat, sub_mul, add_mul,
    ← add_mul, ← Real.two_mul_sin_mul_cos]
  ring

private lemma deriv_wave_step (n : ℕ) (j : ℤ) :
    deriv (wave (n + 1) j) = fun x =>
      (1 / 2 : ℝ) * deriv (wave n j) x -
      (1 / 4 : ℝ) * (deriv (wave n (j - 2)) x + deriv (wave n (j + 2)) x) := by
  funext x
  rw [wave_step]
  exact (((wave_diff n j x).hasDerivAt.const_mul (1 / 2 : ℝ)).fun_sub
    (((wave_diff n (j - 2) x).hasDerivAt.fun_add
      (wave_diff n (j + 2) x).hasDerivAt).const_mul (1 / 4 : ℝ))).deriv

private lemma deriv_wave_zero (j : ℤ) :
    deriv (wave 0 j) = fun x => (j : ℝ) * cos ((j.natAbs : ℝ) * x) := by
  funext x
  have hj : (j.natAbs : ℝ) = |(j : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [show wave 0 j = fun y => sin ((j : ℝ) * y) by funext y; simp [wave],
    ((hasDerivAt_id' x).const_mul (j : ℝ)).sin.deriv, mul_one, mul_comm _ (j : ℝ), hj]
  rcases le_total 0 (j : ℝ) with hj' | hj'
  · rw [abs_of_nonneg hj']
  · rw [abs_of_nonpos hj', neg_mul, Real.cos_neg]

/-- The coefficients in the wave recurrence have absolute values adding up to one.
Differentiation multiplies each frequency by a factor bounded in magnitude by N. -/
private lemma sample_wave {N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : ∀ j : ℕ, 1 ≤ j → j ≤ N → |sample a u (fun x => cos ((j : ℝ) * x))| ≤ δ)
    (n : ℕ) (j : ℤ) (hj : j.natAbs + 2 * n ≤ N) :
    |sample a u (deriv (wave n j))| ≤ (N : ℝ) * δ := by
  induction n generalizing j with
  | zero =>
    rw [deriv_wave_zero, sample_mul, abs_mul]
    by_cases h : j = 0
    · simp [h, mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hδ]
    have hj' : j.natAbs ≤ N := by omega
    have hjr : |(j : ℝ)| ≤ (N : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast hj'
    exact mul_le_mul hjr (hc j.natAbs (by omega) hj') (abs_nonneg _) (by positivity)
  | succ n ih =>
    rw [deriv_wave_step, sample_sub, sample_mul, sample_mul, sample_add]
    have h₀ := abs_le.mp (ih j (by omega))
    have h₁ := abs_le.mp (ih (j - 2) (by omega))
    have h₂ := abs_le.mp (ih (j + 2) (by omega))
    rw [abs_le]
    constructor <;> linarith only [h₀.1, h₀.2, h₁.1, h₁.2, h₂.1, h₂.2]

private lemma deriv_wave_one (n : ℕ) :
    deriv (wave n 1) = fun x => (2 * (n : ℝ) + 1) * (cos x * sin x ^ (2 * n)) := by
  funext x
  rw [show wave n 1 = fun y => sin y ^ (2 * n + 1) by
    funext y; simp [wave, pow_succ']]
  rw [((Real.hasDerivAt_sin x).fun_pow (2 * n + 1)).deriv, Nat.add_sub_cancel]
  push_cast
  ring

private lemma deriv_wave_two (n : ℕ) :
    deriv (wave n 2) = fun x =>
      (2 * (2 * (n : ℝ) + 1)) * sin x ^ (2 * n) -
      (2 * (2 * (n : ℝ) + 2)) * sin x ^ (2 * (n + 1)) := by
  funext x
  rw [show wave n 2 = fun y => 2 * (sin y ^ (2 * n + 1) * cos y) by
    funext y; simp only [wave, Int.cast_ofNat, Real.sin_two_mul, pow_succ]; ring]
  rw [((((Real.hasDerivAt_sin x).fun_pow (2 * n + 1)).fun_mul
    (Real.hasDerivAt_cos x)).const_mul 2).deriv, Nat.add_sub_cancel,
    Nat.mul_add, Nat.mul_one, pow_add, pow_succ]
  push_cast
  linear_combination (2 * (2 * (n : ℝ) + 1) * sin x ^ (2 * n)) * Real.sin_sq_add_cos_sq x

/-- Frequencies one and two give, respectively, a bound for the odd part
and a recurrence for the even moments with the same factors as `coeff`. -/
private lemma sample_bounds (n : ℕ) {E : ℝ} (hE : 0 ≤ E)
    (hw : ∀ r : ℕ, r < n → ∀ j : ℤ, j.natAbs ≤ 2 → |sample a u (deriv (wave r j))| ≤ E) :
    |sample a u (fun x => approxSign n (cos x))| ≤ (n : ℝ) * E ∧
    sample a u (fun x => sin x ^ (2 * n)) ≤ coeff n * (m : ℝ) + (n : ℝ) * E := by
  induction n with
  | zero =>
    simp only [approxSign, sample, coeff, mul_zero, zero_mul, sum_const_zero, abs_zero, Nat.cast_zero,
      le_refl, pow_zero, mul_one, one_mul, add_zero, true_and]
    calc
      _ ≤ ∑ _i : Fin m, (1 : ℝ) := sum_le_sum fun i _ => by unfold ind; split <;> norm_num
      _ = _ := by simp
  | succ n ih =>
    obtain ⟨hodd, heven⟩ := ih fun r hr => hw r (by omega)
    constructor
    · have h := hw n (by omega) 1 (by decide)
      rw [deriv_wave_one, sample_mul, abs_mul, abs_of_nonneg (by positivity :
        0 ≤ 2 * (n : ℝ) + 1)] at h
      have h' : |sample a u (fun x => cos x * sin x ^ (2 * n))| ≤ E :=
        le_trans (le_mul_of_one_le_left (abs_nonneg _) (by simp)) h
      have hstep : (fun x => approxSign (n + 1) (cos x)) = fun x =>
          approxSign n (cos x) + coeff n * (cos x * sin x ^ (2 * n)) := by
        funext x
        rw [approxSign, pow_mul, Real.sin_sq]
      rw [hstep, sample_add, sample_mul]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (coeff_nonneg n), Nat.cast_succ, add_mul, one_mul]
      exact add_le_add hodd ((mul_le_of_le_one_left (abs_nonneg _) (coeff_le_one n)).trans h')
    · have h := hw n (by omega) 2 (by decide)
      rw [deriv_wave_two, sample_sub, sample_mul, sample_mul] at h
      have hmul := mul_le_mul_of_nonneg_left heven
        (by positivity : 0 ≤ 2 * (2 * (n : ℝ) + 1))
      apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * (2 * (n : ℝ) + 2))
      rw [Nat.cast_succ]
      have heq := congrArg (fun x => x * (m : ℝ)) (coeff_step n)
      linarith only [hmul, (abs_le.mp h).1, heq, hE, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hE]

private lemma count_aux (n : ℕ) {E t s : ℝ} (hE : 0 ≤ E) (ht : 0 ≤ t)
    (hnt : (n : ℝ) * t ^ 2 ≤ 1 / 2) (hs : s = 1 ∨ s = -1)
    (hw : ∀ r : ℕ, r < n → ∀ j : ℤ, j.natAbs ≤ 2 → |sample a u (deriv (wave r j))| ≤ E) :
    (∑ i, ind (a i)) ≤ 2 * (∑ i, ind (a i ∧ t < s * cos (u i))) +
      4 * (coeff n * (m : ℝ)) + 5 * ((n : ℝ) * E) := by
  have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hsum : (∑ i, ind (a i)) + s * sample a u (fun x => approxSign n (cos x)) ≤
      2 * (∑ i, ind (a i ∧ t < s * cos (u i))) + 4 * sample a u (fun x => sin x ^ (2 * n)) := by
    simp only [sample, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : a i
    · have hx : |s * cos (u i)| ≤ 1 := by
        rw [abs_mul, hsabs, one_mul]
        exact abs_cos_le_one _
      have ha : approxSign n (s * cos (u i)) = s * approxSign n (cos (u i)) := by
        rcases hs with rfl | rfl <;> simp [approx_neg]
      have he : 1 - (s * cos (u i)) ^ 2 = sin (u i) ^ 2 := by
        rcases hs with rfl | rfl <;> simp [Real.sin_sq]
      have h := pointwise n hx ht hnt
      rw [ha, he, ← pow_mul] at h
      simpa [ind, hi] using h
    · simp [ind, hi]
  obtain ⟨hodd, heven⟩ := sample_bounds a u n hE hw
  have hsodd : |s * sample a u (fun x => approxSign n (cos x))| ≤ (n : ℝ) * E := by
    rw [abs_mul, hsabs, one_mul]
    exact hodd
  linarith only [hsum, heven, (abs_le.mp hsodd).1]

private lemma coeff_bound (k : ℕ) (hk : 1 ≤ k) :
    coeff ((20 * k) ^ 2) ≤ 1 / (20 * (k : ℝ)) := by
  rw [le_div_iff₀ (by positivity)]
  have h := coeff_sq ((20 * k) ^ 2)
  push_cast at h
  nlinarith only [h, sq_nonneg (coeff ((20 * k) ^ 2)),
    sq_nonneg (coeff ((20 * k) ^ 2) * (20 * (k : ℝ)) - 1)]

private lemma error_bound (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (((20 * k) ^ 2 : ℕ) : ℝ) * ((((100 * k) ^ 6 : ℕ) : ℝ) *
      ((m : ℝ) / (100 * (k : ℝ)) ^ 12)) ≤ (m : ℝ) / (20 * (k : ℝ)) := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  push_cast
  field_simp
  linarith [one_le_pow₀ hk' (n := 3)]

end Fejer

open Fejer in
/-- Small nonconstant cosine moments force at least half the selected sample,
up to the stated error, to pass the signed cosine test. -/
theorem cosine_count (m k : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) (a : Fin m → Prop)
    (u : Fin m → ℝ) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hc : ∀ j : ℕ, 1 ≤ j → j ≤ (100 * k)^6 →
      |∑ i, ind (a i) * Real.cos ((j : ℝ) * u i)| ≤ (m : ℝ) / (100 * (k : ℝ))^12) :
    (∑ i, ind (a i)) / 2 ≤
      (∑ i, ind (a i ∧ 1 / (100 * (k : ℝ)) < s * Real.cos (u i))) + (m : ℝ) / (4 * (k : ℝ)) := by
  let n := (20 * k) ^ 2
  let N := (100 * k) ^ 6
  let δ := (m : ℝ) / (100 * (k : ℝ)) ^ 12
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hn : 2 * n ≤ N := by
    calc
      2 * n ≤ (100 * k) ^ 2 := by unfold n; nlinarith [Nat.zero_le (k ^ 2)]
      _ ≤ N := Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 6)
  have ht : (n : ℝ) * (1 / (100 * (k : ℝ))) ^ 2 ≤ 1 / 2 := by
    unfold n
    push_cast
    field_simp
    norm_num
  have hw (r : ℕ) (hr : r < n) (j : ℤ) (hj : j.natAbs ≤ 2) :
      |sample a u (deriv (wave r j))| ≤ (N : ℝ) * δ :=
    sample_wave a u hδ hc r j (by change j.natAbs + 2 * r ≤ N; omega)
  have h := count_aux a u n (mul_nonneg (Nat.cast_nonneg N) hδ) (by positivity) ht hs hw
  have hcoeff : coeff n * (m : ℝ) ≤ (m : ℝ) / (20 * (k : ℝ)) := by
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left (coeff_bound k hk) (Nat.cast_nonneg m)
  have herr : (n : ℝ) * ((N : ℝ) * δ) ≤ (m : ℝ) / (20 * (k : ℝ)) := error_bound m k hm hk
  have hscale : (m : ℝ) / (4 * (k : ℝ)) = 5 * ((m : ℝ) / (20 * (k : ℝ))) := by
    field_simp
    ring
  rw [hscale]
  linarith only [h, hcoeff, herr, show 0 ≤ (m : ℝ) / (20 * (k : ℝ)) by positivity]

end FOne
