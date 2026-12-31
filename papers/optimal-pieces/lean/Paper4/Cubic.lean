import Paper4.MacroFour
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.LinearAlgebra.Lagrange

/-!
# Paper 4: the cubic function in dimension four (Sections 9.4 and 9.5)

A point `x` of four-space gives the function `a ↦ x₀ cos a + x₁ sin a + x₂ cos 3a + x₃ sin 3a`. It is a homogeneous cubic in
`cos a` and `sin a`. For times `γ σ` with `γ → 0` it approaches, after division by its size, a polynomial of degree at most three in
`σ` that does not vanish. We prove what we need for such polynomials: two zeros with the signs of two marks, three zeros, and long
runs.
-/

namespace Paper4

open Filter Topology Polynomial
open scoped RealInnerProductSpace

local notation "𝔽" => EuclideanSpace ℝ (Fin 4)

section Function

/-- The rotation through `a` in the first and through `3 a` in the second plane. -/
noncomputable def turn4 (a : ℝ) : 𝔽 ≃ₗᵢ[ℝ] 𝔽 := torus a (3 * a)

theorem turn4_add (a b : ℝ) (x : 𝔽) : turn4 (a + b) x = turn4 a (turn4 b x) := by
  rw [turn4, mul_add, torus_add]
  rfl

theorem turn4_zero (x : 𝔽) : turn4 0 x = x := by
  rw [turn4, mul_zero, torus_zero]

theorem refR_turn4 (a : ℝ) (x : 𝔽) : refR (turn4 a x) = turn4 a (refR x) := by
  rw [refR, turn4, ← torus_add, ← torus_add, add_comm a, add_comm (3 * a)]

noncomputable def cube (x : 𝔽) (a : ℝ) : ℝ :=
  x 0 * Real.cos a + x 1 * Real.sin a + x 2 * Real.cos (3 * a) + x 3 * Real.sin (3 * a)

noncomputable def dcube (x : 𝔽) (a : ℝ) : ℝ :=
  -x 0 * Real.sin a + x 1 * Real.cos a - 3 * x 2 * Real.sin (3 * a) + 3 * x 3 * Real.cos (3 * a)

theorem inner_turn4_E (x : 𝔽) (a : ℝ) : ⟪turn4 (-a) x, refE4⟫ = cube x a := by
  rw [inner_refE4, turn4, torus_apply, cube, mul_neg, Real.cos_neg, Real.sin_neg, Real.cos_neg, Real.sin_neg]
  simp
  ring

theorem inner_turn4_D (x : 𝔽) (a : ℝ) : ⟪turn4 (-a) x, refD4⟫ = dcube x a := by
  rw [inner_refD4, turn4, torus_apply, dcube, mul_neg, Real.cos_neg, Real.sin_neg, Real.cos_neg, Real.sin_neg]
  simp
  ring

theorem hasDerivAt_cube (x : 𝔽) (a : ℝ) : HasDerivAt (cube x) (dcube x a) a := by
  have h1 : HasDerivAt (fun a : ℝ => 3 * a) 3 a := by simpa using (hasDerivAt_id a).const_mul 3
  have h2 := (Real.hasDerivAt_cos (3 * a)).comp a h1
  have h3 := (Real.hasDerivAt_sin (3 * a)).comp a h1
  have h4 := ((((Real.hasDerivAt_cos a).const_mul (x 0)).add ((Real.hasDerivAt_sin a).const_mul (x 1))).add (h2.const_mul (x 2))).add
    (h3.const_mul (x 3))
  refine h4.congr_deriv ?_
  rw [dcube]
  ring

theorem continuous_cube : Continuous fun p : 𝔽 × ℝ => cube p.1 p.2 := by
  unfold cube
  fun_prop

theorem continuous_dcube : Continuous fun p : 𝔽 × ℝ => dcube p.1 p.2 := by
  unfold dcube
  fun_prop

theorem cube_zero (x : 𝔽) : cube x 0 = ⟪x, refE4⟫ := by
  rw [cube, inner_refE4]
  simp

theorem dcube_zero (x : 𝔽) : dcube x 0 = ⟪x, refD4⟫ := by
  rw [dcube, inner_refD4]
  simp

/-- The coefficients of the homogeneous cubic. -/
def coef (x : 𝔽) : Fin 4 → ℝ := ![x 0 + x 2, x 1 + 3 * x 3, x 0 - 3 * x 2, x 1 - x 3]

theorem coef_eq_zero {x : 𝔽} (h : coef x = 0) : x = 0 := by
  have h0 : x 0 + x 2 = 0 := congrFun h 0
  have h1 : x 1 + 3 * x 3 = 0 := congrFun h 1
  have h2 : x 0 - 3 * x 2 = 0 := congrFun h 2
  have h3 : x 1 - x 3 = 0 := congrFun h 3
  exact eq_zero_of_coords (by linarith) (by linarith) (by linarith) (by linarith)

theorem cube_eq (x : 𝔽) (a : ℝ) : cube x a = coef x 0 * Real.cos a ^ 3 + coef x 1 * Real.cos a ^ 2 * Real.sin a +
    coef x 2 * Real.cos a * Real.sin a ^ 2 + coef x 3 * Real.sin a ^ 3 := by
  have h := Real.sin_sq_add_cos_sq a
  rw [cube, Real.cos_three_mul, Real.sin_three_mul]
  simp only [coef, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (-x 0 * Real.cos a - x 1 * Real.sin a + 3 * x 2 * Real.cos a - 3 * x 3 * Real.sin a) * h

theorem dcube_eq (x : 𝔽) (a : ℝ) : dcube x a = -3 * coef x 0 * Real.cos a ^ 2 * Real.sin a +
    coef x 1 * (Real.cos a ^ 3 - 2 * Real.cos a * Real.sin a ^ 2) +
    coef x 2 * (2 * Real.cos a ^ 2 * Real.sin a - Real.sin a ^ 3) + 3 * coef x 3 * Real.cos a * Real.sin a ^ 2 := by
  have h := Real.sin_sq_add_cos_sq a
  rw [dcube, Real.cos_three_mul, Real.sin_three_mul]
  simp only [coef, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (x 0 * Real.sin a - x 1 * Real.cos a + 9 * x 2 * Real.sin a + 9 * x 3 * Real.cos a) * h

end Function

section Polynomials

/-- A polynomial of degree at most three and its derivative. -/
def poly3 (c : Fin 4 → ℝ) (s : ℝ) : ℝ := c 0 + c 1 * s + c 2 * s ^ 2 + c 3 * s ^ 3

def dpoly3 (c : Fin 4 → ℝ) (s : ℝ) : ℝ := c 1 + 2 * c 2 * s + 3 * c 3 * s ^ 2

variable {c : Fin 4 → ℝ}

theorem eq_zero_of_four (h0 : c 0 = 0) (h1 : c 1 = 0) (h2 : c 2 = 0) (h3 : c 3 = 0) : c = 0 := by
  funext i
  fin_cases i
  exacts [h0, h1, h2, h3]

/-- **Two zeros.** If the derivative at the second zero is at most zero, and the one at the first zero is at most minus half of
it, then the leading coefficient is negative. -/
theorem two_zeros (hc : c ≠ 0) {s t : ℝ} (hst : s ≠ t) (hs : poly3 c s = 0) (ht : poly3 c t = 0) (h1 : dpoly3 c t ≤ 0)
    (h2 : 2 * dpoly3 c s ≤ -dpoly3 c t) : c 3 < 0 := by
  have h3 : c 1 + c 2 * (s + t) + c 3 * (s ^ 2 + s * t + t ^ 2) = 0 := by
    have h4 : (s - t) * (c 1 + c 2 * (s + t) + c 3 * (s ^ 2 + s * t + t ^ 2)) = 0 := by
      rw [poly3] at hs ht
      linear_combination hs - ht
    exact (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 hst)
  set X := c 2 + c 3 * (2 * s + t) with hX
  set Y := c 2 + c 3 * (s + 2 * t) with hY
  have h4 : dpoly3 c s = -((t - s) * X) := by
    rw [dpoly3, hX]
    linear_combination h3
  have h5 : dpoly3 c t = (t - s) * Y := by
    rw [dpoly3, hY]
    linear_combination h3
  have h6 : (t - s) * Y - (t - s) * X = c 3 * (t - s) ^ 2 := by
    rw [hX, hY]
    ring
  rw [h4, h5] at h2
  rw [h5] at h1
  have h7 : 0 < (t - s) ^ 2 := pow_pos_of_ne_zero' (sub_ne_zero.2 hst.symm)
  have h8 : c 3 * (t - s) ^ 2 ≤ 0 := by linarith
  have h9 : c 3 ≤ 0 := by
    by_contra h10
    exact absurd h8 (not_le.2 (mul_pos (not_le.1 h10) h7))
  refine lt_of_le_of_ne h9 fun h10 => hc ?_
  rw [h10, zero_mul] at h6
  have h11 : (t - s) * X = 0 := by linarith
  have h12 : c 2 = 0 := by
    have h13 := (mul_eq_zero.1 h11).resolve_left (sub_ne_zero.2 hst.symm)
    rw [hX, h10, zero_mul, add_zero] at h13
    exact h13
  have h13 : c 1 = 0 := by
    rw [h12, h10] at h3
    linarith
  have h14 : c 0 = 0 := by
    rw [poly3, h13, h12, h10] at hs
    linarith
  exact eq_zero_of_four h14 h13 h12 h10
where
  pow_pos_of_ne_zero' {z : ℝ} (hz : z ≠ 0) : 0 < z ^ 2 := by positivity

/-- **Three zeros.** The derivatives at three zeros cannot all be at most zero. -/
theorem three_zeros {s t u : ℝ} (hst : s < t) (htu : t < u) (hs : poly3 c s = 0) (ht : poly3 c t = 0) (hu : poly3 c u = 0)
    (h1 : dpoly3 c s ≤ 0) (h2 : dpoly3 c t ≤ 0) : c = 0 := by
  have h3 : c 1 + c 2 * (s + t) + c 3 * (s ^ 2 + s * t + t ^ 2) = 0 := by
    have h4 : (s - t) * (c 1 + c 2 * (s + t) + c 3 * (s ^ 2 + s * t + t ^ 2)) = 0 := by
      rw [poly3] at hs ht
      linear_combination hs - ht
    exact (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 hst.ne)
  have h5 : c 1 + c 2 * (t + u) + c 3 * (t ^ 2 + t * u + u ^ 2) = 0 := by
    have h4 : (t - u) * (c 1 + c 2 * (t + u) + c 3 * (t ^ 2 + t * u + u ^ 2)) = 0 := by
      rw [poly3] at ht hu
      linear_combination ht - hu
    exact (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 htu.ne)
  have h6 : c 2 + c 3 * (s + t + u) = 0 := by
    have h4 : (s - u) * (c 2 + c 3 * (s + t + u)) = 0 := by linear_combination h3 - h5
    exact (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 (hst.trans htu).ne)
  have h7 : dpoly3 c s = c 3 * ((t - s) * (u - s)) := by
    rw [dpoly3]
    linear_combination h3 + (s - t) * h6
  have h8 : dpoly3 c t = -(c 3 * ((t - s) * (u - t))) := by
    rw [dpoly3]
    linear_combination h3 + (t - s) * h6
  have h9 : 0 < (t - s) * (u - s) := mul_pos (sub_pos.2 hst) (sub_pos.2 (hst.trans htu))
  have h10 : 0 < (t - s) * (u - t) := mul_pos (sub_pos.2 hst) (sub_pos.2 htu)
  have h11 : c 3 = 0 := by
    rw [h7] at h1
    rw [h8] at h2
    refine le_antisymm ?_ ?_
    · by_contra h12
      exact absurd h1 (not_le.2 (mul_pos (not_le.1 h12) h9))
    · by_contra h12
      have h13 := mul_neg_of_neg_of_pos (not_le.1 h12) h10
      linarith
  have h12 : c 2 = 0 := by
    rw [h11] at h6
    linarith
  have h13 : c 1 = 0 := by
    rw [h11, h12] at h3
    linarith
  have h14 : c 0 = 0 := by
    rw [poly3, h11, h12, h13] at hs
    linarith
  exact eq_zero_of_four h14 h13 h12 h11

/-- Four values at points with distances at least one bound all other values. -/
theorem cubic_bound (c : Fin 4 → ℝ) {a : Fin 4 → ℝ} (ha : ∀ i j, i ≠ j → 1 ≤ |a i - a j|) {s B : ℝ} (hs : ∀ i, |s - a i| ≤ B) :
    |poly3 c s| ≤ B ^ 3 * ∑ i, |poly3 c (a i)| := by
  set p : ℝ[X] := C (c 0) + C (c 1) * X + C (c 2) * X ^ 2 + C (c 3) * X ^ 3 with hp
  have hev : ∀ z, p.eval z = poly3 c z := fun z => by simp [hp, poly3]
  have hdeg : p.degree < (Finset.univ : Finset (Fin 4)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    refine lt_of_le_of_lt (b := 3) ?_ (by norm_num)
    rw [hp]
    compute_degree
  have hinj : Set.InjOn a (Finset.univ : Finset (Fin 4)) := by
    intro i _ j _ hij
    by_contra h
    have h1 := ha i j h
    rw [hij, sub_self, abs_zero] at h1
    norm_num at h1
  have h1 := Lagrange.eq_interpolate hinj hdeg
  have h2 : poly3 c s = ∑ i, poly3 c (a i) * ∏ j ∈ Finset.univ.erase i, ((a i - a j)⁻¹ * (s - a j)) := by
    rw [← hev, h1, Lagrange.interpolate_apply, eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_mul, eval_C, hev, Lagrange.basis, eval_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [Lagrange.basisDivisor]
  rw [h2, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, mul_comm, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h3 : ∏ j ∈ Finset.univ.erase i, |(a i - a j)⁻¹ * (s - a j)| ≤ ∏ _j ∈ Finset.univ.erase i, B := by
    refine Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j hj => ?_
    rw [abs_mul, abs_inv]
    have h4 := ha i j (Finset.ne_of_mem_erase hj).symm
    calc |a i - a j|⁻¹ * |s - a j| ≤ 1 * B :=
          mul_le_mul (inv_le_one_of_one_le₀ h4) (hs j) (abs_nonneg _) zero_le_one
      _ = B := one_mul B
  rwa [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h3

/-- **No long runs.** The values at times with steps `2` or `-3` cannot each be at least the sum of the earlier ones. -/
theorem no_long_cubic_run {σ : ℕ → ℝ} (hσ : ∀ j < 23, σ (j + 1) = σ j + 2 ∨ σ (j + 1) = σ j - 3)
    (h : ∀ j ≤ 23, ∑ i ∈ Finset.range j, |poly3 c (σ i)| ≤ |poly3 c (σ j)|) : c = 0 := by
  have hstep : ∀ i j : ℕ, i ≤ j → j ≤ 23 → |σ j - σ i| ≤ 3 * (j - i : ℝ) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; simp
    | succ j hij ih =>
      intro hj
      have h1 := ih (by omega)
      rw [abs_le] at h1 ⊢
      push_cast
      rcases hσ j (by omega) with h2 | h2 <;> rw [h2] <;> constructor <;> linarith [h1.1, h1.2]
  set a : Fin 4 → ℝ := fun i => σ i with ha
  have hdist : ∀ i j : Fin 4, i ≠ j → 1 ≤ |a i - a j| := by
    have h1 := hσ 0 (by norm_num)
    have h2 := hσ 1 (by norm_num)
    have h3 := hσ 2 (by norm_num)
    norm_num at h1 h2 h3
    have e0 : a 0 = σ 0 := rfl
    have e1 : a 1 = σ 1 := rfl
    have e2 : a 2 = σ 2 := rfl
    have e3 : a 3 = σ 3 := rfl
    intro i j hij
    rw [le_abs]
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, e0, e1, e2, e3]
           rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
             first
               | (left; linarith)
               | (right; linarith))
  set S : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, |poly3 c (σ i)| with hS
  have hdouble : ∀ n, n ≤ 19 → 2 ^ n * S 4 ≤ S (4 + n) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := h (4 + n) (by omega)
      have h3 : S (4 + (n + 1)) = S (4 + n) + |poly3 c (σ (4 + n))| := Finset.sum_range_succ _ _
      rw [h3, pow_succ]
      change S (4 + n) ≤ _ at h2
      linarith
  have h1 := hdouble 19 le_rfl
  have h2 := h 23 le_rfl
  have h3 : ∑ i, |poly3 c (a i)| = S 4 := (Finset.sum_range fun i => |poly3 c (σ i)|).symm
  have h4 := cubic_bound c hdist (s := σ 23) (B := 69) fun i => by
    have h5 := hstep i 23 (by omega) le_rfl
    refine h5.trans ?_
    have h6 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    push_cast
    linarith
  rw [h3] at h4
  change S 23 ≤ _ at h2
  have h5 : S 4 ≤ 0 := by
    norm_num at h1 h4
    linarith
  -- so the polynomial vanishes at four points, and hence everywhere
  have h6 : ∀ s, poly3 c s = 0 := by
    intro s
    obtain ⟨B, hB⟩ : ∃ B, ∀ i, |s - a i| ≤ B :=
      ⟨∑ i, |s - a i|, fun i => Finset.single_le_sum (f := fun i => |s - a i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)⟩
    have h7 := cubic_bound c hdist hB
    have h8 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    rw [h3] at h7
    have h9 : B ^ 3 * S 4 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h8 3) h5
    exact abs_eq_zero.1 (le_antisymm (h7.trans h9) (abs_nonneg _))
  have e0 := h6 0
  have e1 := h6 1
  have e2 := h6 (-1)
  have e3 := h6 2
  simp only [poly3] at e0 e1 e2 e3
  norm_num at e0 e1 e2 e3
  exact eq_zero_of_four (by linarith) (by linarith) (by linarith) (by linarith)

end Polynomials

section Zoom

variable {Ω : Type*} {𝓤 : Filter Ω} {γ ν : Ω → ℝ} {x : Ω → 𝔽} {c : Fin 4 → ℝ}

/-- The cubic of `x` at times of the order `γ`, divided by its size `ν`, approaches the polynomial with the coefficients `c`. -/
structure Zoom (𝓤 : Filter Ω) (γ : Ω → ℝ) (x : Ω → 𝔽) (ν : Ω → ℝ) (c : Fin 4 → ℝ) : Prop where
  pos : ∀ᶠ ω in 𝓤, 0 < ν ω
  ne : c ≠ 0
  tendsto : ∀ k : Fin 4, Tendsto (fun ω => coef (x ω) k * γ ω ^ (k : ℕ) / ν ω) 𝓤 (𝓝 (c k))

/-- Along an ultrafilter there is a limit. -/
theorem exists_zoom (𝓥 : Ultrafilter Ω) (hγ : ∀ᶠ ω in (𝓥 : Filter Ω), 0 < γ ω) (hx : ∀ᶠ ω in (𝓥 : Filter Ω), x ω ≠ 0) :
    ∃ ν c, Zoom 𝓥 γ x ν c := by
  set v : Ω → Fin 4 → ℝ := fun ω k => coef (x ω) k * γ ω ^ (k : ℕ) with hv
  have hne : ∀ᶠ ω in (𝓥 : Filter Ω), v ω ≠ 0 := by
    filter_upwards [hγ, hx] with ω h1 h2 h3
    refine h2 (coef_eq_zero (funext fun k => ?_))
    have h4 : coef (x ω) k * γ ω ^ (k : ℕ) = 0 := congrFun h3 k
    exact (mul_eq_zero.1 h4).resolve_right (pow_ne_zero _ h1.ne')
  have h1 : ∀ᶠ ω in (𝓥 : Filter Ω), ‖(‖v ω‖)⁻¹ • v ω‖ = 1 := by
    filter_upwards [hne] with ω h
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
  obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : Fin 4 → ℝ) 1).ultrafilter_le_nhds (𝓥.map fun ω => (‖v ω‖)⁻¹ • v ω) (by
    rw [le_principal_iff]
    exact h1.mono fun ω h => mem_closedBall_zero_iff.2 h.le)
  have hc' : Tendsto (fun ω => (‖v ω‖)⁻¹ • v ω) 𝓥 (𝓝 c) := hc
  refine ⟨fun ω => ‖v ω‖, c, hne.mono fun ω h => norm_pos_iff.2 h, ?_, fun k => ?_⟩
  · intro h2
    have h3 : Tendsto (fun ω => ‖(‖v ω‖)⁻¹ • v ω‖) 𝓥 (𝓝 ‖c‖) := hc'.norm
    have h4 : ‖c‖ = 1 := tendsto_nhds_unique h3 (tendsto_const_nhds.congr' (h1.mono fun ω h => h.symm))
    rw [h2, norm_zero] at h4
    exact zero_ne_one h4
  · refine ((continuous_apply k).tendsto c).comp hc' |>.congr fun ω => ?_
    change (‖v ω‖)⁻¹ * (coef (x ω) k * γ ω ^ (k : ℕ)) = _
    rw [mul_comm, div_eq_mul_inv]

theorem sin_eq_sinc (t : ℝ) : Real.sin t = t * Real.sinc t := by
  by_cases h : t = 0
  · rw [h, Real.sin_zero, zero_mul]
  · rw [Real.sinc_of_ne_zero h, mul_div_cancel₀ _ h]

variable {σ : Ω → ℝ} {s : ℝ}

theorem Zoom.cube (h : Zoom 𝓤 γ x ν c) (hγ : Tendsto γ 𝓤 (𝓝 0)) (hσ : Tendsto σ 𝓤 (𝓝 s)) :
    Tendsto (fun ω => Paper4.cube (x ω) (γ ω * σ ω) / ν ω) 𝓤 (𝓝 (poly3 c s)) := by
  have h1 : Tendsto (fun ω => γ ω * σ ω) 𝓤 (𝓝 0) := by simpa using hγ.mul hσ
  have h2 : Tendsto (fun ω => Real.cos (γ ω * σ ω)) 𝓤 (𝓝 1) := by
    have h := (Real.continuous_cos.tendsto 0).comp h1
    rwa [Real.cos_zero] at h
  have h3 : Tendsto (fun ω => σ ω * Real.sinc (γ ω * σ ω)) 𝓤 (𝓝 s) := by
    simpa using hσ.mul ((Real.continuous_sinc.tendsto 0).comp h1)
  have h4 := ((((h.tendsto 0).mul (h2.pow 3)).add (((h.tendsto 1).mul (h2.pow 2)).mul h3)).add
    (((h.tendsto 2).mul h2).mul (h3.pow 2))).add ((h.tendsto 3).mul (h3.pow 3))
  have h5 : c 0 * 1 ^ 3 + c 1 * 1 ^ 2 * s + c 2 * 1 * s ^ 2 + c 3 * s ^ 3 = poly3 c s := by
    rw [poly3]
    ring
  rw [h5] at h4
  refine h4.congr fun ω => ?_
  rw [cube_eq, sin_eq_sinc]
  simp only [Fin.isValue, Fin.coe_ofNat_eq_mod]
  ring

theorem Zoom.dcube (h : Zoom 𝓤 γ x ν c) (hγ : Tendsto γ 𝓤 (𝓝 0)) (hσ : Tendsto σ 𝓤 (𝓝 s)) :
    Tendsto (fun ω => γ ω * Paper4.dcube (x ω) (γ ω * σ ω) / ν ω) 𝓤 (𝓝 (dpoly3 c s)) := by
  have h1 : Tendsto (fun ω => γ ω * σ ω) 𝓤 (𝓝 0) := by simpa using hγ.mul hσ
  have h2 : Tendsto (fun ω => Real.cos (γ ω * σ ω)) 𝓤 (𝓝 1) := by
    have h := (Real.continuous_cos.tendsto 0).comp h1
    rwa [Real.cos_zero] at h
  have h3 : Tendsto (fun ω => σ ω * Real.sinc (γ ω * σ ω)) 𝓤 (𝓝 s) := by
    simpa using hσ.mul ((Real.continuous_sinc.tendsto 0).comp h1)
  have h4 := ((((h.tendsto 0).mul (((hγ.pow 2).mul (h2.pow 2)).mul h3)).const_mul (-3)).add
    ((h.tendsto 1).mul ((h2.pow 3).sub (((hγ.pow 2).mul h2).mul (h3.pow 2) |>.const_mul 2)))).add
    (((h.tendsto 2).mul ((((h2.pow 2).mul h3).const_mul 2).sub ((hγ.pow 2).mul (h3.pow 3)))).add
      ((((h.tendsto 3).mul h2).mul (h3.pow 2)).const_mul 3))
  have h5 : -3 * (c 0 * (0 ^ 2 * 1 ^ 2 * s)) + c 1 * (1 ^ 3 - 2 * (0 ^ 2 * 1 * s ^ 2)) +
      (c 2 * (2 * (1 ^ 2 * s) - 0 ^ 2 * s ^ 3) + 3 * (c 3 * 1 * s ^ 2)) = dpoly3 c s := by
    rw [dpoly3]
    ring
  rw [h5] at h4
  refine h4.congr fun ω => ?_
  rw [dcube_eq, sin_eq_sinc]
  simp only [Fin.isValue, Fin.coe_ofNat_eq_mod]
  ring

/-- Along another family that follows the given one there is the same limit. -/
theorem Zoom.comp {Ω' : Type*} {𝓥 : Filter Ω'} {f : Ω' → Ω} (h : Zoom 𝓤 γ x ν c) (hf : Tendsto f 𝓥 𝓤) :
    Zoom 𝓥 (fun ω => γ (f ω)) (fun ω => x (f ω)) (fun ω => ν (f ω)) c :=
  ⟨hf.eventually h.pos, h.ne, fun k => (h.tendsto k).comp hf⟩

theorem continuous_poly3 (c : Fin 4 → ℝ) : Continuous (poly3 c) := by
  unfold poly3
  fun_prop

theorem continuous_dpoly3 (c : Fin 4 → ℝ) : Continuous (dpoly3 c) := by
  unfold dpoly3
  fun_prop

/-- **The rescaled functions converge uniformly for bounded times, together with their derivatives.** -/
theorem Zoom.uniformly (h : Zoom 𝓤 γ x ν c) (hγ : Tendsto γ 𝓤 (𝓝 0)) (B : ℝ) :
    TendstoUniformlyOn (fun ω s => Paper4.cube (x ω) (γ ω * s) / ν ω) (poly3 c) 𝓤 (Set.Icc (-B) B) ∧
      TendstoUniformlyOn (fun ω s => γ ω * Paper4.dcube (x ω) (γ ω * s) / ν ω) (dpoly3 c) 𝓤 (Set.Icc (-B) B) := by
  have key : ∀ {F : Ω → ℝ → ℝ} {f : ℝ → ℝ}, Continuous f → (∀ s, Tendsto (fun y : Ω × ℝ => F y.1 y.2) (𝓤 ×ˢ 𝓝 s) (𝓝 (f s))) →
      TendstoUniformlyOn F f 𝓤 (Set.Icc (-B) B) := by
    intro F f hf hF
    rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc, tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro s _
    have h1 : Tendsto (fun y : Ω × ℝ => (f y.2, F y.1 y.2)) (𝓤 ×ˢ 𝓝 s) (𝓝 (f s, f s)) :=
      ((hf.tendsto s).comp tendsto_snd).prodMk_nhds (hF s)
    exact (h1.mono_left (prod_mono le_rfl nhdsWithin_le_nhds)).mono_right (nhds_le_uniformity _)
  exact ⟨key (continuous_poly3 c) fun s => (h.comp tendsto_fst).cube (hγ.comp tendsto_fst) tendsto_snd,
    key (continuous_dpoly3 c) fun s => (h.comp tendsto_fst).dcube (hγ.comp tendsto_fst) tendsto_snd⟩

/-- If the leading coefficient is negative, then the points approach the position of a triple zero. -/
theorem Zoom.atTriple [𝓤.NeBot] (h : Zoom 𝓤 γ x ν c) (hγ : Tendsto γ 𝓤 (𝓝 0)) (hpos : ∀ᶠ ω in 𝓤, 0 < γ ω) {X : 𝔽}
    (hx : Tendsto x 𝓤 (𝓝 X)) (hX : X ≠ 0) (h3 : c 3 < 0) : AtTriple X := by
  have hcoef : ∀ k, Tendsto (fun ω => coef (x ω) k) 𝓤 (𝓝 (coef X k)) := by
    have h1 : Continuous fun y : 𝔽 => coef y := by
      unfold coef
      fun_prop
    exact fun k => (((continuous_apply k).comp h1).tendsto X).comp hx
  have hsmall : ∀ k : Fin 4, (k : ℕ) < 3 → coef X k = 0 := by
    intro k hk
    have h1 := ((h.tendsto k).div (h.tendsto 3) h3.ne).mul ((hγ.pow (3 - (k : ℕ))).mul (hcoef 3))
    rw [zero_pow (by omega), zero_mul, mul_zero] at h1
    refine tendsto_nhds_unique (hcoef k) (h1.congr' ?_)
    filter_upwards [h.pos, hpos, (h.tendsto 3).eventually_ne h3.ne] with ω h4 h5 h6
    have h7 : coef (x ω) 3 ≠ 0 := by
      intro h8
      rw [h8, zero_mul, zero_div] at h6
      exact h6 rfl
    have h8 : γ ω ^ 3 = γ ω ^ (k : ℕ) * γ ω ^ (3 - (k : ℕ)) := by rw [← pow_add, Nat.add_sub_cancel' hk.le]
    have h9 : ((3 : Fin 4) : ℕ) = 3 := rfl
    rw [Pi.div_apply, h9, h8]
    have h10 := h5.ne'
    have h11 := h4.ne'
    field_simp
  have h0 := hsmall 0 (by norm_num)
  have h1 := hsmall 1 (by norm_num)
  have h2 := hsmall 2 (by norm_num)
  have h4 : coef X 3 ≤ 0 := by
    refine le_of_tendsto (hcoef 3) ?_
    filter_upwards [h.pos, hpos, (h.tendsto 3).eventually_lt_const h3] with ω h5 h6 h7
    by_contra h8
    have h9 : 0 < coef (x ω) 3 * γ ω ^ ((3 : Fin 4) : ℕ) / ν ω := div_pos (mul_pos (not_le.1 h8) (pow_pos h6 _)) h5
    exact lt_asymm h7 h9
  have h5 : coef X 3 ≠ 0 := fun h6 => hX (coef_eq_zero (eq_zero_of_four h0 h1 h2 h6))
  have h6 : coef X 3 < 0 := lt_of_le_of_ne h4 h5
  simp only [coef, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h6
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end Zoom

end Paper4
