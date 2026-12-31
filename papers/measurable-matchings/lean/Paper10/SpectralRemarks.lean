import Paper10.Coloring
import Paper10.PropEleven
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation

/-!
# Paper 10: remarks on the spectral condition (Section 9)

`ratio_matching` deduces from Proposition 11 that a regular graph of degree `d ≥ 2` on an atomless space has a Borel matching covering
almost every vertex if the supremum `m₁` of the quotients is at most `2 m₀`. `triangle_example` shows that this fails with atoms: on the
triangle with uniform measure both numbers are `3`. The last part explains the choice of the number `t = 0.5468` in degree three.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

section Ratio

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} {G : SimpleGraph X} {d : ℕ} [StandardBorelSpace X]
  [IsProbabilityMeasure μ]

/-- For a set `I` of positive measure without edges between its points, the quotient for `1_I - μ(I)` is `d / (1 - μ(I)) > d`. -/
theorem lt_highest (hG : R.IsGraph G) (hd : 0 < d) (hreg : ∀ x, deg G x = d) : (d : ℝ) < highest μ G := by
  obtain ⟨φ, hφ⟩ := exists_measurableEmbedding_real X
  obtain ⟨c, hc, hcol⟩ := exists_coloring hG hφ.injective hφ.measurable
  -- one of the colors has positive measure
  obtain ⟨n, hn⟩ : ∃ n, 0 < μ (c ⁻¹' {n}) := by
    refine exists_measure_pos_of_not_measure_iUnion_null ?_
    rw [← preimage_iUnion, iUnion_of_singleton, preimage_univ, measure_univ]; exact one_ne_zero
  set I := c ⁻¹' {n} with hI
  have hIm : MeasurableSet I := hc (measurableSet_singleton n)
  have hIe : ∀ x ∈ I, ∀ y, G.Adj x y → y ∉ I := fun x hx y e hy => hcol x y e (hx.trans hy.symm)
  -- all edges at `I` leave `I`
  have h1 : cut μ G I Iᶜ = d * μ I := by
    rw [cut, ← setLIntegral_const]
    refine setLIntegral_congr_fun hIm fun x hx => ?_
    have h2 : G.neighborSet x ∩ Iᶜ = G.neighborSet x := inter_eq_left.2 fun y hy => hIe x hx y hy
    simp only [h2, encard_eq_deg hG, hreg]
  have hIpos : 0 < μ.real I := ENNReal.toReal_pos hn.ne' (measure_ne_top _ _)
  have hIc : 0 < μ.real Iᶜ := by
    refine ENNReal.toReal_pos (fun h2 => ?_) (measure_ne_top _ _)
    have h3 : cut μ G I Iᶜ ≤ d * μ Iᶜ := by
      rw [cut_symm hG hIm hIm.compl]; exact cut_le hG (fun x => (hreg x).le) hIm
    rw [h1, h2, mul_zero, nonpos_iff_eq_zero, mul_eq_zero] at h3
    exact h3.elim (by exact_mod_cast hd.ne') hn.ne'
  obtain ⟨h2, h3⟩ := integral_indicator_sub (μ := μ) hIm
  have h4 : (d * μ.real I) / (μ.real I * μ.real Iᶜ) ∈ quotients μ G := by
    refine ⟨fun x => I.indicator 1 x - μ.real I, (memLp_indicator_const 2 hIm.nullMeasurableSet 1 (.inr (measure_ne_top μ I))).sub
      (memLp_const _), h2, ?_, ?_⟩
    · rw [h3]; positivity
    · rw [h3, lap_inner_indicator hG hreg hIm, h1, ENNReal.toReal_mul, ENNReal.toReal_natCast]; rfl
  refine lt_of_lt_of_le ?_ (le_highest hG hreg h4)
  rw [lt_div_iff₀ (mul_pos hIpos hIc), probReal_compl_eq_one_sub hIm]
  have : (0 : ℝ) < d := by exact_mod_cast hd
  nlinarith [mul_pos this (mul_pos hIpos hIpos)]

/-- The right side of (28) is less than one. -/
theorem spectralBound_lt_one (hd : 2 ≤ d) {s : ℕ} (hs : IsLeast {n : ℕ | Odd n ∧ d < n} s) : spectralBound d s < 1 := by
  have hds : (d : ℝ) + 1 ≤ s := by exact_mod_cast hs.1.2
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hq0 : 0 ≤ ((d : ℝ) - 2) / s := div_nonneg (by linarith) (by linarith)
  have hq1 : ((d : ℝ) - 2) / s < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hq2 : ((d : ℝ) - 2) / s ≤ d - 2 := div_le_self (by linarith) (by linarith)
  rw [spectralBound]
  have h1 : 0 < 1 / ((d : ℝ) - 1 - ((d : ℝ) - 2) / s) := one_div_pos.2 (by linarith)
  nlinarith

/-- **The remark after Proposition 11.** If `μ` has no atoms and the supremum `m₁` of the quotients is at most `2 m₀`, then (28) holds, and
so a Borel matching covers almost every vertex. -/
theorem ratio_matching {h : ℕ → PartialEquiv X X} (hG : IsGivenBy G μ h) (hfin : ∀ x, (G.neighborSet x).Finite) (hd : 2 ≤ d)
    (hreg : ∀ x, deg G x = d) (h0 : ∀ x, μ {x} = 0) (h1 : highest μ G ≤ 2 * lowest μ G) :
    (∀ s, IsLeast {n : ℕ | Odd n ∧ d < n} s → spectralBound d s < lowest μ G) ∧
      ∃ m : X → X, IsMatching G m ∧ Measurable m ∧ ∀ᵐ x ∂μ, m x ≠ x := by
  have h2 := lt_highest (hG.isGraph hfin) (by omega) hreg
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h3 : ∀ s, IsLeast {n : ℕ | Odd n ∧ d < n} s → spectralBound d s < lowest μ G := fun s hs => by
    have := spectralBound_lt_one hd hs; linarith
  refine ⟨h3, ?_⟩
  have h4 : ∃ n : ℕ, Odd n ∧ d < n := ⟨2 * d + 1, ⟨d, rfl⟩, by omega⟩
  classical
  have h5 : IsLeast {n : ℕ | Odd n ∧ d < n} (Nat.find h4) := ⟨Nat.find_spec h4, fun n hn => Nat.find_min' h4 hn⟩
  exact proposition11 hG hfin hd hreg h0 h5 (h3 _ h5)

end Ratio

section Triangle

/-- The uniform probability measure on three points. -/
noncomputable def uniformThree : Measure (Fin 3) := (3 : ℝ≥0∞)⁻¹ • Measure.count

theorem uniformThree_apply (S : Set (Fin 3)) : uniformThree S = (3 : ℝ≥0∞)⁻¹ * S.encard := by
  rw [uniformThree, _root_.smul_apply, Measure.count_apply (Set.toFinite S).measurableSet, smul_eq_mul]

instance : IsProbabilityMeasure uniformThree := ⟨by
  rw [uniformThree_apply, encard_univ]
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

theorem integral_uniformThree (f : Fin 3 → ℝ) : ∫ x, f x ∂uniformThree = (f 0 + f 1 + f 2) / 3 := by
  rw [uniformThree, integral_smul_measure, integral_count, Fin.sum_univ_three, smul_eq_mul, ENNReal.toReal_inv]
  norm_num; ring

/-- The triangle is given by the rotation of the three points. -/
theorem triangle_isGivenBy : IsGivenBy (⊤ : SimpleGraph (Fin 3)) uniformThree fun _ => (Equiv.addRight (1 : Fin 3)).toPartialEquiv where
  iso i := by
    refine ⟨MeasurableSet.univ, fun B _ => (Set.toFinite _).measurableSet, fun B _ _ => (Set.toFinite _).measurableSet, fun B _ _ => ?_⟩
    rw [uniformThree_apply, uniformThree_apply]
    exact congrArg (fun n : ℕ∞ => (3 : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞)) ((Equiv.addRight (1 : Fin 3)).injective.encard_image B)
  adj_iff x y := by
    simp only [SimpleGraph.top_adj, exists_const]
    change x ≠ y ↔ (x ∈ univ ∧ x + 1 = y) ∨ (y ∈ univ ∧ y + 1 = x)
    simp only [mem_univ, true_and]
    revert x y; decide

theorem lap_triangle (f : Fin 3 → ℝ) (x : Fin 3) : lap ⊤ f x = 3 * f x - (f 0 + f 1 + f 2) := by
  classical
  have h1 : ∀ x : Fin 3, (⊤ : SimpleGraph (Fin 3)).neighborSet x = ((Finset.univ.erase x : Finset (Fin 3)) : Set (Fin 3)) := fun x => by
    ext y; simp [ne_comm]
  rw [lap_eq fun x => Set.toFinite _, h1, Finset.tsum_subtype' _ fun y => f x - f y, Finset.sum_erase _ (sub_self _), Fin.sum_univ_three]
  ring

/-- **The triangle.** For the triangle with uniform measure both extrema of the quotients are `3`. But its single odd component violates (2)
with `A = ∅` for every constant `c`. -/
theorem triangle_example : lowest uniformThree ⊤ = 3 ∧ highest uniformThree ⊤ = 3 ∧ omega uniformThree ⊤ ∅ = 3⁻¹ ∧
    ∀ c, ¬StrictTutte uniformThree (⊤ : SimpleGraph (Fin 3)) c := by
  have h1 : quotients uniformThree (⊤ : SimpleGraph (Fin 3)) = {3} := by
    ext q
    constructor
    · rintro ⟨f, -, h2, h3, rfl⟩
      have h4 : f 0 + f 1 + f 2 = 0 := by rw [integral_uniformThree] at h2; linarith
      have h5 : ∀ x, lap ⊤ f x * f x = 3 * f x ^ 2 := fun x => by rw [lap_triangle, h4]; ring
      rw [mem_singleton_iff, integral_congr_ae (Filter.Eventually.of_forall h5), integral_const_mul, mul_div_assoc, div_self h3, mul_one]
    · rintro rfl
      let f : Fin 3 → ℝ := ![1, -1, 0]
      have h2 : ∫ x, f x ∂uniformThree = 0 := by rw [integral_uniformThree]; simp [f]
      have h3 : ∫ x, f x ^ 2 ∂uniformThree = 2 / 3 := by rw [integral_uniformThree]; simp [f]; norm_num
      have h4 : f 0 + f 1 + f 2 = 0 := by simp [f]
      have h5 : ∀ x, lap ⊤ f x * f x = 3 * f x ^ 2 := fun x => by rw [lap_triangle, h4]; ring
      refine ⟨f, MemLp.of_discrete, h2, by rw [h3]; norm_num, ?_⟩
      rw [integral_congr_ae (Filter.Eventually.of_forall h5), integral_const_mul, h3]; norm_num
  have hG := triangle_isGivenBy.isGraph fun x => Set.toFinite _
  have h2 : omega uniformThree (⊤ : SimpleGraph (Fin 3)) ∅ = 3⁻¹ := by
    have h3 : oddComps (⊤ : SimpleGraph (Fin 3)) ∅ = {univ} := by
      have h4 : ∀ x : Fin 3, comp ⊤ ∅ x = univ := fun x => by
        rw [comp_empty]
        refine eq_univ_of_forall fun y => ?_
        by_cases h : x = y
        · exact h ▸ SimpleGraph.Reachable.refl x
        · exact ((SimpleGraph.top_adj x y).2 h).reachable
      ext K
      constructor
      · rintro ⟨x, -, rfl, -⟩; exact h4 x
      · rintro rfl
        exact ⟨0, notMem_empty _, (h4 0).symm, Set.toFinite _, by rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]; decide⟩
    rw [omega, (isFam_oddComps hG MeasurableSet.empty).count_eq_measure (T := {0}) (measurableSet_singleton _) (by rw [h3]; simp) (by
      rw [h3]; rintro K rfl; exact ⟨0, ⟨mem_univ _, rfl⟩, fun y hy => hy.2⟩), uniformThree_apply, encard_singleton]
    simp
  refine ⟨by rw [lowest, h1, csInf_singleton], by rw [highest, h1, csSup_singleton], h2, fun c h3 => ?_⟩
  have h4 := h3 ∅ MeasurableSet.empty
  rw [h2, measureReal_empty, mul_zero, ENNReal.toReal_inv] at h4
  norm_num at h4

end Triangle

section Choice

/-- The bound `λ` as a function of `t`, in degree three. -/
noncomputable def lamOf (t : ℝ) : ℝ := (1 - t) * (2 - 1 / t)
/-- The number `w` as a function of `t`. -/
noncomputable def wOf (t : ℝ) : ℝ := 1 - lamOf t / 2
/-- The number `v` as a function of `t`. -/
noncomputable def vOf (t : ℝ) : ℝ := (3 - lamOf t) * wOf t - 2

theorem lamOf_eq {t : ℝ} (ht : t ≠ 0) : lamOf t = 3 - 2 * t - 1 / t := by rw [lamOf]; field_simp; ring

/-- The bound `λ` increases on `1 / 2 < t < 1 / √2`. -/
theorem lamOf_strictMono : StrictMonoOn lamOf (Ioo (1 / 2) (1 / √2)) := by
  intro s ⟨hs, _⟩ t ⟨_, ht⟩ hst
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have h2 : (0 : ℝ) < √2 := by positivity
  have h1 : 2 * (s * t) < 1 := by
    have h3 : t * √2 < 1 := (lt_div_iff₀ h2).1 ht
    have h4 : (t * √2) ^ 2 < 1 := by
      have : 0 ≤ t * √2 := by positivity
      nlinarith
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at h4
    nlinarith
  rw [lamOf_eq hs0.ne', lamOf_eq ht0.ne']
  have h5 : 1 / s - 1 / t = (t - s) / (s * t) := by field_simp
  have h6 : 2 * (t - s) < (t - s) / (s * t) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith [mul_pos hs0 ht0]
  linarith

theorem lamOf_lt_one {t : ℝ} (ht : 0 < t) : lamOf t < 1 := by
  have h1 : 0 < 2 * t + 1 / t - 2 := by
    rw [show 2 * t + 1 / t - 2 = (t ^ 2 + (t - 1) ^ 2) / t by field_simp; ring]; positivity
  rw [lamOf_eq ht.ne']; linarith

theorem wOf_pos {t : ℝ} (ht : 0 < t) : 0 < wOf t := by rw [wOf]; linarith [lamOf_lt_one ht]

/-- The formula `v / w = 3 - λ - 2 / w`, and the test at the boundary vertices in the form `(t + 1 / t) v / w ≤ 2`. -/
theorem vOf_div_wOf {t : ℝ} (ht : 0 < t) : vOf t / wOf t = 3 - lamOf t - 2 / wOf t ∧
    ((3 - lamOf t - t) * vOf t ≤ 2 * wOf t ↔ (t + 1 / t) * (vOf t / wOf t) ≤ 2) := by
  have hw := wOf_pos ht
  constructor
  · rw [vOf]; field_simp
  · rw [← mul_div_assoc, div_le_iff₀ hw, show 3 - lamOf t - t = t + 1 / t by rw [lamOf_eq ht.ne']; ring]

/-- Both factors of this test decrease on `1 / 2 < t < 1 / √2`. -/
theorem factors_strictAnti : StrictAntiOn (fun t : ℝ => t + 1 / t) (Ioo (1 / 2) (1 / √2)) ∧
    StrictAntiOn (fun t : ℝ => vOf t / wOf t) (Ioo (1 / 2) (1 / √2)) := by
  have h2 : (1 : ℝ) / √2 < 1 := (div_lt_one (by positivity)).2 (by rw [Real.lt_sqrt (by norm_num)]; norm_num)
  constructor
  · intro s ⟨hs, _⟩ t ⟨_, ht⟩ hst
    have hs0 : 0 < s := by linarith
    have ht0 : 0 < t := by linarith
    have h1 : s * t < 1 := by nlinarith
    have h3 : 1 / s - 1 / t = (t - s) / (s * t) := by field_simp
    have h4 : t - s < (t - s) / (s * t) := by rw [lt_div_iff₀ (by positivity)]; nlinarith
    change t + 1 / t < s + 1 / s
    linarith
  · intro s hs t ht hst
    have hs0 : 0 < s := by linarith [hs.1]
    have ht0 : 0 < t := by linarith [ht.1]
    change vOf t / wOf t < vOf s / wOf s
    rw [(vOf_div_wOf hs0).1, (vOf_div_wOf ht0).1]
    have h3 := lamOf_strictMono hs ht hst
    have h4 : wOf t < wOf s := by rw [wOf, wOf]; linarith
    have h5 : 2 / wOf s < 2 / wOf t := div_lt_div_of_pos_left two_pos (wOf_pos ht0) h4
    linarith

/-- **The choice of `t`.** On the grid with the step `10⁻⁴` the number `0.5468` is the first one greater than `1 / 2` that passes the test
`(3 - λ - t) v ≤ 2 w` at the boundary vertices. -/
theorem choice_of_t : (∀ k : ℕ, 5000 < k → k < 5468 → 2 * wOf (k / 10 ^ 4) < (3 - lamOf (k / 10 ^ 4) - k / 10 ^ 4) * vOf (k / 10 ^ 4)) ∧
    (3 - lamOf (5468 / 10 ^ 4) - 5468 / 10 ^ 4) * vOf (5468 / 10 ^ 4) < 2 * wOf (5468 / 10 ^ 4) := by
  constructor
  · intro k h1 h2
    set t : ℝ := k / 10 ^ 4 with ht
    have h3 : (1 : ℝ) / 2 < t := by
      rw [ht, lt_div_iff₀ (by norm_num)]; have : (5001 : ℝ) ≤ k := by exact_mod_cast h1
      linarith
    have h4 : t ≤ 5467 / 10 ^ 4 := by
      rw [ht]; gcongr; exact_mod_cast Nat.lt_succ_iff.1 h2
    have ht0 : 0 < t := by linarith
    -- both factors decrease
    have h5 : lamOf t ≤ lamOf (5467 / 10 ^ 4) := by
      rcases eq_or_lt_of_le h4 with h | h
      · rw [h]
      · refine (lamOf_strictMono ⟨h3, lt_of_le_of_lt h4 ?_⟩ ⟨by norm_num, ?_⟩ h).le <;>
        · rw [lt_div_iff₀ (by positivity)]
          have : √2 < 1.5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
          linarith
    have h6 : (5467 : ℝ) / 10 ^ 4 + 1 / (5467 / 10 ^ 4) ≤ t + 1 / t := by
      have h7 : t + 1 / t - (5467 / 10 ^ 4 + 1 / (5467 / 10 ^ 4)) = (5467 / 10 ^ 4 - t) * (1 / (t * (5467 / 10 ^ 4)) - 1) := by
        field_simp; ring
      have h8 : 1 ≤ 1 / (t * (5467 / 10 ^ 4)) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      nlinarith [mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h8)]
    have h7 : 3 - lamOf t - t = t + 1 / t := by rw [lamOf_eq ht0.ne']; ring
    have h8 : lamOf t ≤ 2116911 / 27335000 := h5.trans (le_of_eq (by norm_num [lamOf]))
    have h9 : (2.3758 : ℝ) ≤ t + 1 / t := le_trans (by norm_num) h6
    rw [h7, vOf, wOf]
    set l := lamOf t with hl
    -- the product at `0.5467` is already greater than two
    have h10 : 0 ≤ (3 - l) * (1 - l / 2) - 2 := by nlinarith
    have h11 := mul_le_mul_of_nonneg_right h9 h10
    nlinarith [mul_nonneg (sub_nonneg.2 h8) (sub_nonneg.2 h8)]
  · norm_num [wOf, vOf, lamOf]

end Choice

end Paper10
