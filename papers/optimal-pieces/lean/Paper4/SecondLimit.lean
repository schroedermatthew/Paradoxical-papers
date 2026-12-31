import Paper4.MacroStart

/-!
# Paper 4: the second limit (Sections 9.4 and 9.5)

The angle `γ` of the C edges tends to zero. We show that walks of forced choices on the sphere become the walks of `MacroWalk`. Two
marks at different times of the order `γ` force a triple zero of the limiting cubic.
-/

namespace Paper4

open Filter Topology
open scoped RealInnerProductSpace

local notation "𝔽" => EuclideanSpace ℝ (Fin 4)

section Basic

theorem continuous_turn4 : Continuous fun p : ℝ × 𝔽 => turn4 p.1 p.2 := by
  have h : (fun p : ℝ × 𝔽 => turn4 p.1 p.2) = fun p : ℝ × 𝔽 =>
      !₂[Real.cos p.1 * p.2 0 - Real.sin p.1 * p.2 1, Real.sin p.1 * p.2 0 + Real.cos p.1 * p.2 1,
        Real.cos (3 * p.1) * p.2 2 - Real.sin (3 * p.1) * p.2 3, Real.sin (3 * p.1) * p.2 2 + Real.cos (3 * p.1) * p.2 3] :=
    funext fun p => by rw [turn4, torus_apply]
  rw [h]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

theorem tendsto_turn4 {Ω : Type*} {𝓤 : Filter Ω} {s : Ω → ℝ} {s₀ : ℝ} {x : Ω → 𝔽} {X : 𝔽} (hs : Tendsto s 𝓤 (𝓝 s₀))
    (hx : Tendsto x 𝓤 (𝓝 X)) : Tendsto (fun ω => turn4 (s ω) (x ω)) 𝓤 (𝓝 (turn4 s₀ X)) :=
  Tendsto.comp (g := fun p : ℝ × 𝔽 => turn4 p.1 p.2) (f := fun ω => (s ω, x ω)) (continuous_turn4.tendsto (s₀, X))
    (hs.prodMk_nhds hx)

theorem tendsto_cube {Ω : Type*} {𝓤 : Filter Ω} {s : Ω → ℝ} {s₀ : ℝ} {x : Ω → 𝔽} {X : 𝔽} (hs : Tendsto s 𝓤 (𝓝 s₀))
    (hx : Tendsto x 𝓤 (𝓝 X)) : Tendsto (fun ω => cube (x ω) (s ω)) 𝓤 (𝓝 (cube X s₀)) :=
  Tendsto.comp (g := fun p : 𝔽 × ℝ => cube p.1 p.2) (f := fun ω => (x ω, s ω)) (continuous_cube.tendsto (X, s₀))
    (hx.prodMk_nhds hs)

theorem tendsto_dcube {Ω : Type*} {𝓤 : Filter Ω} {s : Ω → ℝ} {s₀ : ℝ} {x : Ω → 𝔽} {X : 𝔽} (hs : Tendsto s 𝓤 (𝓝 s₀))
    (hx : Tendsto x 𝓤 (𝓝 X)) : Tendsto (fun ω => dcube (x ω) (s ω)) 𝓤 (𝓝 (dcube X s₀)) :=
  Tendsto.comp (g := fun p : 𝔽 × ℝ => dcube p.1 p.2) (f := fun ω => (x ω, s ω)) (continuous_dcube.tendsto (X, s₀))
    (hx.prodMk_nhds hs)

theorem atMark_iff {x : 𝔽} : AtMark x ↔ cube x 0 = 0 ∧ dcube x 0 ≤ 0 := by rw [cube_zero, dcube_zero, AtMark]

theorem atMark_turn4 {x : 𝔽} {s : ℝ} : AtMark (turn4 (-s) x) ↔ cube x s = 0 ∧ dcube x s ≤ 0 := by
  rw [AtMark, inner_turn4_E, inner_turn4_D]

theorem atMark_of_tendsto {Ω : Type*} {𝓤 : Filter Ω} [𝓤.NeBot] {x : Ω → 𝔽} {X : 𝔽} (h : ∀ᶠ ω in 𝓤, AtMark (x ω))
    (hx : Tendsto x 𝓤 (𝓝 X)) : AtMark X :=
  ⟨tendsto_nhds_unique (hx.inner tendsto_const_nhds) (tendsto_const_nhds.congr' (h.mono fun _ hω => hω.1.symm)),
    le_of_tendsto (hx.inner tendsto_const_nhds) (h.mono fun _ hω => hω.2)⟩

/-- The mean value theorem on either side of zero. -/
theorem cube_slope (x : 𝔽) (s : ℝ) : ∃ ξ, |ξ| ≤ |s| ∧ cube x s - cube x 0 = s * dcube x ξ := by
  have hc : Continuous (cube x) := continuous_iff_continuousAt.2 fun t => (hasDerivAt_cube x t).continuousAt
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · obtain ⟨ξ, h1, h2⟩ := exists_hasDerivAt_eq_slope (cube x) (dcube x) hs hc.continuousOn fun t _ => hasDerivAt_cube x t
    refine ⟨ξ, ?_, ?_⟩
    · rw [abs_of_neg h1.2, abs_of_neg hs]
      linarith [h1.1]
    · have h3 : (0 : ℝ) - s ≠ 0 := by linarith
      rw [eq_div_iff h3] at h2
      linarith
  · exact ⟨0, le_rfl, by simp⟩
  · obtain ⟨ξ, h1, h2⟩ := exists_hasDerivAt_eq_slope (cube x) (dcube x) hs hc.continuousOn fun t _ => hasDerivAt_cube x t
    refine ⟨ξ, ?_, ?_⟩
    · rw [abs_of_pos h1.1, abs_of_pos hs]
      exact h1.2.le
    · have h3 : s - (0 : ℝ) ≠ 0 := by linarith
      rw [eq_div_iff h3] at h2
      linarith

end Basic

variable {Ω : Type*} {𝓥 : Ultrafilter Ω}

section Times

variable {x : Ω → 𝔽} {X : 𝔽} (hx : Tendsto x 𝓥 (𝓝 X))
include hx

/-- If the sign of the cubic changes from the sign of `s` at time `0` to the opposite one at time `s`, then the limit is the position
of a mark. -/
theorem atMark_of_turn {s : Ω → ℝ} (hs : Tendsto s 𝓥 (𝓝 0)) (hne : ∀ᶠ ω in (𝓥 : Filter Ω), s ω ≠ 0)
    (h1 : ∀ᶠ ω in (𝓥 : Filter Ω), 0 ≤ s ω * cube (x ω) 0) (h2 : ∀ᶠ ω in (𝓥 : Filter Ω), s ω * cube (x ω) (s ω) ≤ 0) :
    AtMark X := by
  have h3 : Tendsto (fun ω => cube (x ω) 0) 𝓥 (𝓝 (cube X 0)) := tendsto_cube tendsto_const_nhds hx
  have h4 : Tendsto (fun ω => cube (x ω) (s ω)) 𝓥 (𝓝 (cube X 0)) := tendsto_cube hs hx
  rw [atMark_iff]
  constructor
  · have h5 : ∀ᶠ ω in (𝓥 : Filter Ω), 0 < s ω ∨ s ω < 0 := hne.mono fun ω hω => (lt_or_gt_of_ne hω).symm
    rcases Ultrafilter.eventually_or.1 h5 with h6 | h6
    · refine le_antisymm (le_of_tendsto h4 ?_) (ge_of_tendsto h3 ?_)
      · filter_upwards [h6, h2] with ω h7 h8
        by_contra h9
        exact absurd h8 (not_le.2 (mul_pos h7 (not_le.1 h9)))
      · filter_upwards [h6, h1] with ω h7 h8
        by_contra h9
        exact absurd h8 (not_le.2 (mul_neg_of_pos_of_neg h7 (not_le.1 h9)))
    · refine le_antisymm (le_of_tendsto h3 ?_) (ge_of_tendsto h4 ?_)
      · filter_upwards [h6, h1] with ω h7 h8
        by_contra h9
        exact absurd h8 (not_le.2 (mul_neg_of_neg_of_pos h7 (not_le.1 h9)))
      · filter_upwards [h6, h2] with ω h7 h8
        by_contra h9
        exact absurd h8 (not_le.2 (mul_pos_of_neg_of_neg h7 (not_le.1 h9)))
  · choose ξ hξ1 hξ2 using fun ω => cube_slope (x ω) (s ω)
    have h5 : Tendsto ξ 𝓥 (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      have h6 := hs.abs
      rw [abs_zero] at h6
      exact squeeze_zero (fun ω => abs_nonneg _) hξ1 h6
    refine le_of_tendsto (tendsto_dcube h5 hx) ?_
    filter_upwards [hne, h1, h2] with ω h6 h7 h8
    have h9 : s ω ^ 2 * dcube (x ω) (ξ ω) ≤ 0 := by
      have h10 : s ω ^ 2 * dcube (x ω) (ξ ω) = s ω * cube (x ω) (s ω) - s ω * cube (x ω) 0 := by
        linear_combination (-s ω) * hξ2 ω
      linarith
    by_contra h10
    have h11 : 0 < s ω ^ 2 := by positivity
    exact absurd h9 (not_le.2 (mul_pos h11 (not_le.1 h10)))

variable (hX : X ≠ 0) {ρ : Ω → ℝ} (hρ : Tendsto ρ 𝓥 (𝓝 0)) (hρ' : ∀ᶠ ω in (𝓥 : Filter Ω), 0 < ρ ω)
  {s t u : Ω → ℝ} {s₀ t₀ u₀ : ℝ} (hs : Tendsto s 𝓥 (𝓝 s₀)) (ht : Tendsto t 𝓥 (𝓝 t₀))
include hX hρ hρ' hs ht

/-- **Two zeros that come together.** -/
theorem atTriple_of_two (hst : s₀ ≠ t₀) (h1 : ∀ᶠ ω in (𝓥 : Filter Ω), cube (x ω) (ρ ω * s ω) = 0)
    (h2 : ∀ᶠ ω in (𝓥 : Filter Ω), cube (x ω) (ρ ω * t ω) = 0) (h3 : ∀ᶠ ω in (𝓥 : Filter Ω), dcube (x ω) (ρ ω * t ω) ≤ 0)
    (h4 : ∀ᶠ ω in (𝓥 : Filter Ω), 2 * dcube (x ω) (ρ ω * s ω) ≤ -dcube (x ω) (ρ ω * t ω)) : AtTriple X := by
  obtain ⟨ν, c, hz⟩ := exists_zoom 𝓥 hρ' (hx.eventually_ne hX)
  refine hz.atTriple hρ hρ' hx hX (two_zeros hz.ne hst ?_ ?_ ?_ ?_)
  · refine tendsto_nhds_unique (hz.cube hρ hs) (tendsto_const_nhds.congr' (h1.mono fun ω hω => ?_))
    simp only [hω, zero_div]
  · refine tendsto_nhds_unique (hz.cube hρ ht) (tendsto_const_nhds.congr' (h2.mono fun ω hω => ?_))
    simp only [hω, zero_div]
  · refine le_of_tendsto (hz.dcube hρ ht) ?_
    filter_upwards [h3, hρ', hz.pos] with ω h5 h6 h7
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h6.le h5) h7.le
  · refine le_of_tendsto_of_tendsto ((hz.dcube hρ hs).const_mul 2) (hz.dcube hρ ht).neg ?_
    filter_upwards [h4, hρ', hz.pos] with ω h5 h6 h7
    rw [← mul_div_assoc, ← neg_div]
    refine div_le_div_of_nonneg_right ?_ h7.le
    nlinarith

/-- **Three zeros** with derivatives at most zero do not come together. -/
theorem false_of_three (hu : Tendsto u 𝓥 (𝓝 u₀)) (hst : s₀ < t₀) (htu : t₀ < u₀)
    (h1 : ∀ᶠ ω in (𝓥 : Filter Ω), cube (x ω) (ρ ω * s ω) = 0 ∧ dcube (x ω) (ρ ω * s ω) ≤ 0)
    (h2 : ∀ᶠ ω in (𝓥 : Filter Ω), cube (x ω) (ρ ω * t ω) = 0 ∧ dcube (x ω) (ρ ω * t ω) ≤ 0)
    (h3 : ∀ᶠ ω in (𝓥 : Filter Ω), cube (x ω) (ρ ω * u ω) = 0) : False := by
  obtain ⟨ν, c, hz⟩ := exists_zoom 𝓥 hρ' (hx.eventually_ne hX)
  refine hz.ne (three_zeros hst htu ?_ ?_ ?_ ?_ ?_)
  · refine tendsto_nhds_unique (hz.cube hρ hs) (tendsto_const_nhds.congr' (h1.mono fun ω hω => ?_))
    simp only [hω.1, zero_div]
  · refine tendsto_nhds_unique (hz.cube hρ ht) (tendsto_const_nhds.congr' (h2.mono fun ω hω => ?_))
    simp only [hω.1, zero_div]
  · refine tendsto_nhds_unique (hz.cube hρ hu) (tendsto_const_nhds.congr' (h3.mono fun ω hω => ?_))
    simp only [hω, zero_div]
  · refine le_of_tendsto (hz.dcube hρ hs) ?_
    filter_upwards [h1, hρ', hz.pos] with ω h5 h6 h7
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h6.le h5.2) h7.le
  · refine le_of_tendsto (hz.dcube hρ ht) ?_
    filter_upwards [h2, hρ', hz.pos] with ω h5 h6 h7
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h6.le h5.2) h7.le

end Times

variable {γ : Ω → ℝ} (hγ : Tendsto γ 𝓥 (𝓝 0)) (hγ' : ∀ᶠ ω in (𝓥 : Filter Ω), 0 < γ ω)
include hγ hγ'

/-- **No long runs of C edges.** -/
theorem run_absurd {y : ℕ → Ω → 𝔽} {Y : 𝔽} {c : ℕ → Bool} (hy : Tendsto (y 0) 𝓥 (𝓝 Y)) (hY : Y ≠ 0)
    (hstep : ∀ᶠ ω in (𝓥 : Filter Ω), ∀ j < 23, y (j + 1) ω = turn4 (-(unitC (c j) * γ ω)) (y j ω))
    (hsum : ∀ᶠ ω in (𝓥 : Filter Ω), ∀ j < 24, ∑ q ∈ Finset.range j, |⟪y q ω, refE4⟫| ≤ |⟪y j ω, refE4⟫|) : False := by
  obtain ⟨ν, p, hz⟩ := exists_zoom 𝓥 hγ' (hy.eventually_ne hY)
  set σ : ℕ → ℝ := fun j => ∑ i ∈ Finset.range j, unitC (c i) with hσ
  have h1 : ∀ᶠ ω in (𝓥 : Filter Ω), ∀ j ≤ 23, ⟪y j ω, refE4⟫ = cube (y 0 ω) (γ ω * σ j) := by
    filter_upwards [hstep] with ω hω
    have key : ∀ j ≤ 23, y j ω = turn4 (-(γ ω * σ j)) (y 0 ω) := by
      intro j
      induction j with
      | zero => intro _; simp [hσ, turn4_zero]
      | succ j ih =>
        intro hj
        rw [hω j (by omega), ih (by omega), ← turn4_add]
        congr 2
        simp only [hσ, Finset.sum_range_succ]
        ring
    intro j hj
    rw [key j hj, inner_turn4_E]
  refine hz.ne (no_long_cubic_run (σ := σ) (fun j _ => ?_) fun j hj => ?_)
  · simp only [hσ, Finset.sum_range_succ, unitC]
    cases c j
    · right
      simp only [cond_false]
      ring
    · left
      simp only [cond_true]
  · have h2 : ∀ q, Tendsto (fun ω => |cube (y 0 ω) (γ ω * σ q) / ν ω|) 𝓥 (𝓝 |poly3 p (σ q)|) := fun q =>
      (hz.cube hγ tendsto_const_nhds).abs
    refine le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun q _ => h2 q) (h2 j) ?_
    filter_upwards [h1, hsum, hz.pos] with ω h3 h4 h5
    have h6 := h4 j (by omega)
    rw [h3 j hj, Finset.sum_congr rfl fun q hq => by rw [h3 q (by have := Finset.mem_range.1 hq; omega)]] at h6
    simp only [abs_div, abs_of_pos h5]
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right h6 h5.le

variable {r : ℝ} {l : ℕ} {k : ℕ → Kind} {X : Ω → ℕ → 𝔽} {sh : Ω → ℕ → Prop} {Z : ℕ → 𝔽} (hr : 0 < r)
  (hE : ∀ᶠ ω in (𝓥 : Filter Ω), ExactWalk (γ ω) r l k (X ω) (sh ω)) (hZ : ∀ i ≤ l, Tendsto (fun ω => X ω i) 𝓥 (𝓝 (Z i)))
include hr hE hZ

/-- **The second limit of a walk of forced choices.** -/
theorem macroWalk : MacroWalk l k Z := by
  have hR : Continuous refR := refR.continuous
  have hnorm : ∀ i < l, Z i ≠ 0 ∧ Z (i + 1) ≠ 0 := by
    have key : ∀ i ≤ l, (∀ᶠ ω in (𝓥 : Filter Ω), ‖X ω i‖ ^ 2 = r ^ 2) → Z i ≠ 0 := by
      intro i hi h1 h2
      have h3 := tendsto_nhds_unique ((hZ i hi).norm.pow 2) (tendsto_const_nhds.congr' (h1.mono fun _ hω => hω.symm))
      rw [h2, norm_zero, zero_pow two_ne_zero] at h3
      exact (pow_pos hr 2).ne h3
    exact fun i hi => ⟨key i hi.le (hE.mono fun ω hω => (hω.norm i hi).1), key (i + 1) hi (hE.mono fun ω hω => (hω.norm i hi).2)⟩
  have hsmall : ∀ c, Tendsto (fun ω => unitC c * γ ω) 𝓥 (𝓝 0) := fun c => by simpa using hγ.const_mul (unitC c)
  have hstay : ∀ i < l, (k i).isB = false → Z (i + 1) = Z i := by
    intro i hi hB
    rcases Kind.eq_of_not_isB hB with ⟨c, h1⟩ | ⟨c, h1⟩
    · have h2 := tendsto_turn4 (hsmall c) (hZ (i + 1) hi)
      rw [turn4_zero] at h2
      exact tendsto_nhds_unique h2 ((hZ i hi.le).congr' (hE.mono fun ω hω => (hω.fwd i hi c h1).1))
    · have h2 := tendsto_turn4 (hsmall c) (hZ i hi.le)
      rw [turn4_zero] at h2
      exact tendsto_nhds_unique ((hZ (i + 1) hi).congr' (hE.mono fun ω hω => (hω.bwd i hi c h1).1)) h2
  have hshB : ∀ i < l, (k i).isB = true → ∀ᶠ ω in (𝓥 : Filter Ω), sh ω i ∧ sh ω (i + 1) := by
    intro i hi hB
    rcases Kind.eq_of_isB hB with h1 | h1
    · exact hE.mono fun ω hω => (hω.up i hi h1).2.2
    · exact hE.mono fun ω hω => (hω.down i hi h1).2.2
  obtain ⟨ω₀, hω₀⟩ := hE.exists
  refine ⟨hnorm, hω₀.next, fun i hi h1 => ⟨?_, ?_⟩, fun i hi h1 => ⟨?_, ?_⟩, hstay, fun i hi c h1 h2 => ?_, fun i hi h1 c h2 => ?_,
    fun i hi c h1 h2 h3 => ?_, fun u hu => ⟨fun hc => ?_, fun hc => ?_⟩⟩
  · exact tendsto_nhds_unique (hZ (i + 1) hi) (((hR.tendsto _).comp (hZ i hi.le)).congr' (hE.mono fun ω hω => (hω.up i hi h1).1.symm))
  · exact le_of_tendsto ((hZ (i + 1) hi).inner tendsto_const_nhds) (hE.mono fun ω hω => (hω.up i hi h1).2.1)
  · exact tendsto_nhds_unique (hZ i hi.le) (((hR.tendsto _).comp (hZ (i + 1) hi)).congr' (hE.mono fun ω hω => (hω.down i hi h1).1.symm))
  · exact le_of_tendsto ((hZ i hi.le).inner tendsto_const_nhds) (hE.mono fun ω hω => (hω.down i hi h1).2.1)
  · refine atMark_of_tendsto ?_ (hZ i (by omega))
    filter_upwards [hE, hshB (i + 1) hi h2] with ω h3 h4
    exact (h3.fwd i (by omega) c h1).2.2 h4.1
  · rw [← hstay (i + 1) hi (by rw [h2]; rfl)]
    refine atMark_of_tendsto ?_ (hZ (i + 2) hi)
    filter_upwards [hE, hshB i (by omega) h1] with ω h3 h4
    exact (h3.bwd (i + 1) hi c h2).2.2 h4.2
  · -- the label or the direction changes
    rcases Kind.eq_of_not_isB h2 with ⟨c', h4⟩ | ⟨c', h4⟩
    · have hcc : c' = !c := by
        rw [h4] at h3
        cases c <;> cases c' <;> first | rfl | exact absurd rfl h3
      refine atMark_of_turn (s := fun ω => unitC c * γ ω) (hZ i (by omega)) (hsmall c) ?_ ?_ ?_
      · exact hγ'.mono fun ω hω => mul_ne_zero (by cases c <;> norm_num [unitC]) hω.ne'
      · filter_upwards [hE, hγ'] with ω h5 h6
        have h7 := (h5.fwd i (by omega) c h1).2.1
        rw [← cube_zero] at h7
        cases c <;> simp only [unitC, cond_true, cond_false] at h7 ⊢ <;> nlinarith
      · filter_upwards [hE, hγ'] with ω h5 h6
        have h7 := (h5.fwd (i + 1) hi c' h4).2.1
        have h8 := (h5.fwd i (by omega) c h1).1
        have h9 : ⟪X ω (i + 1), refE4⟫ = cube (X ω i) (unitC c * γ ω) := by
          rw [← inner_turn4_E, h8, turn4_neg_apply]
        rw [h9, hcc] at h7
        cases c <;> simp only [unitC, cond_true, cond_false, Bool.not_true, Bool.not_false] at h7 ⊢ <;> nlinarith
    · have hcc : c' = !c := by
        have h5 := hω₀.next i hi
        rw [h1, h4] at h5
        cases c <;> cases c' <;> first | rfl | exact absurd rfl h5
      refine atMark_of_turn (s := fun ω => (unitC c - unitC c') * γ ω) (hZ i (by omega)) ?_ ?_ ?_ ?_
      · simpa using hγ.const_mul (unitC c - unitC c')
      · exact hγ'.mono fun ω hω => mul_ne_zero (by rw [hcc]; cases c <;> norm_num [unitC]) hω.ne'
      · filter_upwards [hE, hγ'] with ω h5 h6
        have h7 := (h5.fwd i (by omega) c h1).2.1
        rw [← cube_zero] at h7
        rw [hcc]
        cases c <;> simp only [unitC, cond_true, cond_false, Bool.not_true, Bool.not_false] at h7 ⊢ <;> nlinarith
      · filter_upwards [hE, hγ'] with ω h5 h6
        have h7 := (h5.bwd (i + 1) hi c' h4).2.1
        have h8 := (h5.fwd i (by omega) c h1).1
        have h10 := (h5.bwd (i + 1) hi c' h4).1
        have h9 : ⟪X ω (i + 2), refE4⟫ = cube (X ω i) ((unitC c - unitC c') * γ ω) := by
          rw [← inner_turn4_E, h8, ← turn4_add, h10]
          congr 3
          ring
        rw [show i + 1 + 1 = i + 2 from rfl, h9, hcc] at h7
        rw [hcc]
        cases c <;> simp only [unitC, cond_true, cond_false, Bool.not_true, Bool.not_false] at h7 ⊢ <;> nlinarith
  · -- 24 steps in the direction of the edges
    choose! c hc using hc
    refine run_absurd (y := fun j ω => X ω (u + j)) (c := c) hγ hγ' (hZ u (by omega)) (hnorm u (by omega)).1 ?_ ?_
    · filter_upwards [hE] with ω h1 j hj
      have h2 := (h1.fwd (u + j) (by omega) (c j) (hc j (by omega))).1
      rw [h2, turn4_neg_apply]
      rfl
    · filter_upwards [hE] with ω h1 j hj
      exact h1.run_fwd u 24 hu (fun j hj => ⟨c j, hc j hj⟩) j hj
  · -- 24 steps against the direction of the edges
    choose! c hc using hc
    refine run_absurd (y := fun j ω => X ω (u + (24 - j))) (c := fun j => c (23 - j)) hγ hγ' (hZ (u + 24) hu)
      (hnorm (u + 23) (by omega)).2 ?_ ?_
    · filter_upwards [hE] with ω h1 j hj
      have h2 := (h1.bwd (u + (23 - j)) (by omega) (c (23 - j)) (hc (23 - j) (by omega))).1
      rw [show u + (23 - j) + 1 = u + (24 - j) by omega] at h2
      rw [h2, turn4_neg_apply, show 24 - (j + 1) = 23 - j by omega]
    · filter_upwards [hE] with ω h1 j hj
      exact h1.run_bwd u 24 hu (fun j hj => ⟨c j, hc j hj⟩) j hj

/-- **The second limit of a walk from a mark.** -/
theorem macroStart (hZ0 : Z 0 ≠ 0) (hM : ∀ᶠ ω in (𝓥 : Filter Ω), AtMark (X ω 0)) (hf : 0 < l → ∀ c, k 0 ≠ .fwd c)
    (hen : 0 < l → ∀ c, k 0 = .bwd c → ∀ᶠ ω in (𝓥 : Filter Ω), ⟪X ω 1, refE4⟫ = 0 ∧ 2 * ⟪X ω 1, refD4⟫ + ⟪X ω 0, refD4⟫ ≤ 0) :
    MacroStart l k Z := by
  have h := macroWalk hγ hγ' hr hE hZ
  refine { h with start := atMark_of_tendsto hM (hZ 0 (Nat.zero_le _)), no_fwd := hf, enter := fun hl c hc => ?_ }
  -- the second point `X 1` belongs to the time `-2 γ` or `3 γ` on the orbit of the mark `X 0`
  have hnext : ∀ᶠ ω in (𝓥 : Filter Ω), X ω 1 = turn4 (-(γ ω * -unitC c)) (X ω 0) := by
    filter_upwards [hE] with ω h1
    rw [(h1.bwd 0 hl c hc).1, mul_neg, neg_neg, mul_comm]
  refine atTriple_of_two (x := fun ω => X ω 0) (hZ 0 (Nat.zero_le _)) hZ0 hγ hγ' (s := fun _ => -unitC c) (t := fun _ => 0)
    tendsto_const_nhds tendsto_const_nhds (by cases c <;> norm_num [unitC]) ?_ ?_ ?_ ?_
  · filter_upwards [hen hl c hc, hnext] with ω h1 h2
    rw [← inner_turn4_E, ← h2]
    exact h1.1
  · filter_upwards [hM] with ω h1
    rw [mul_zero, cube_zero]
    exact h1.1
  · filter_upwards [hM] with ω h1
    rw [mul_zero, dcube_zero]
    exact h1.2
  · filter_upwards [hen hl c hc, hnext] with ω h1 h2
    have h3 := h1.2
    rw [mul_zero, dcube_zero, ← inner_turn4_D, ← h2]
    linarith

end Paper4
