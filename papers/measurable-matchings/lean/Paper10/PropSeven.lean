import Paper10.NullSets
import Paper10.PropEight
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-!
# Paper 10: Propositions 7 and 8 as printed (Sections 6.2 and 7.1)

`constOne`, `constThree` and `shift` are the constants `C₁`, `C₃` and `b` of the paper. They depend only on `c` and `c₀`.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {G : SimpleGraph X} {h : ℕ → PartialEquiv X X} {m : X → X}

/-- The number `P_J`. -/
noncomputable def sumP (μ : Measure X) (G : SimpleGraph X) (c : ℝ) (J : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (J + shift c + 1), avg μ (cost G) j

/-- The number `R_J`. -/
noncomputable def sumR (μ : Measure X) (G : SimpleGraph X) (c : ℝ) (J : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (J + shift c + 1), avg μ (cost G) j ^ 2

/-- The bound `L_J` of (20). -/
noncomputable def pathBound (μ : Measure X) (G : SimpleGraph X) (c c₀ : ℝ) (J : ℕ) : ℝ :=
  constThree c c₀ * sumP μ G c J * sumR μ G c J

theorem lintegral_cost_ne_top [IsFiniteMeasure μ] (hint : ∫⁻ x, (deg G x : ℝ≥0∞) ∂μ ≠ ∞) : ∫⁻ x, (cost G x : ℝ≥0∞) ∂μ ≠ ∞ := by
  have h1 : ∀ x, (cost G x : ℝ≥0∞) = 1 + deg G x := fun x => by rw [cost]; push_cast; rfl
  rw [lintegral_congr h1, lintegral_add_left measurable_const, lintegral_const, one_mul]
  exact ENNReal.add_ne_top.2 ⟨measure_ne_top μ _, hint⟩

variable [StandardBorelSpace X] [IsProbabilityMeasure μ]

/-- **Proposition 7 (growth of the search).** -/
theorem proposition7 (hG : IsGivenBy G μ h) (hfin : ∀ x, (G.neighborSet x).Finite) (hint : ∫⁻ x, (deg G x : ℝ≥0∞) ∂μ ≠ ∞)
    {c₀ c : ℝ} (hc₀ : 0 < c₀) (h1 : Expands μ G c₀) (hc0 : 0 ≤ c) (hc1 : c < 1) (h2 : StrictTutte μ G c) (hm : IsMatching G m)
    (hmm : Measurable m) {J n l τ : ℕ} (hJ : (2 ^ J)⁻¹ ≤ μ.real {x | m x = x})
    (hl : l = 1 + ⌊constOne c c₀ * ∑ j ∈ Finset.range (J + 2), avg μ (cost G) j ^ 2⌋₊) (hτ : τ = 2 * l + 1)
    (hno : ∀ p a, IsAugmenting G m p a → 2 * (n + τ) < a + 1) :
    (1 - c) * μ.real (Tail G m univ n) / 32 ≤
      μ.real (reached G m (n + τ) \ reached G m n) + μ.real (Dbl G m univ (n + τ) \ Dbl G m univ n) := by
  subst hτ
  obtain ⟨φ, hφ⟩ := exists_measurableEmbedding_real X
  have hR := hG.isGraph hfin
  have St : Stage hG.toRel G m n l φ := ⟨hR, hm, hmm, disjoint_od_iff.2 hno, hφ.injective, hφ.measurable⟩
  refine St.growth (lintegral_cost_ne_top hint) (measure_singleton_eq_zero hR (ae_infinite hR hφ.injective hφ.measurable hc1 h2))
    hc₀ h1 hc0 hc1 h2 hJ ?_
  rw [hl]; push_cast
  linarith [Nat.lt_floor_add_one (constOne c c₀ * ∑ j ∈ Finset.range (J + 2), avg μ (cost G) j ^ 2)]

/-- **Proposition 8 (short augmenting paths).** The path avoids any given null set `N`. -/
theorem proposition8 (hG : IsGivenBy G μ h) (hfin : ∀ x, (G.neighborSet x).Finite) (hint : ∫⁻ x, (deg G x : ℝ≥0∞) ∂μ ≠ ∞)
    {c₀ c : ℝ} (hc₀ : 0 < c₀) (h1 : Expands μ G c₀) (hc0 : 0 ≤ c) (hc1 : c < 1) (h2 : StrictTutte μ G c) (hm : IsMatching G m)
    (hmm : Measurable m) {J : ℕ} (hJ : (2 ^ J)⁻¹ ≤ μ.real {x | m x = x}) {N : Set X} (hN : μ N = 0) :
    ∃ p a, IsAugmenting G m p a ∧ (a : ℝ) ≤ pathBound μ G c c₀ J ∧ ∀ i ≤ a, p i ∉ N := by
  obtain ⟨φ, hφ⟩ := exists_measurableEmbedding_real X
  have hR := hG.isGraph hfin
  obtain ⟨Z, hZm, hZ0, hZ, hNZ⟩ := hG.toRel.exists_null (measure_eq_zero_iff_ae_notMem.1 hN)
  have hcost := cost_del hR hZ hZ0
  have hint' : ∫⁻ x, (cost (del G Z) x : ℝ≥0∞) ∂μ ≠ ∞ := by
    rw [lintegral_congr_ae (hcost.mono fun x hx => by rw [hx])]
    exact lintegral_cost_ne_top hint
  have hu : μ.real {x | m x = x} ≤ μ.real {x | cutOff Z m x = x} := measureReal_mono fun x (hx : m x = x) => by
    by_cases hxZ : x ∈ Z
    · exact cutOff_of_mem hxZ
    · exact (cutOff_of_notMem hxZ).trans hx
  obtain ⟨p, a, hp, ha⟩ := short_path (hR.del hZm) hφ.injective hφ.measurable
    (measure_singleton_eq_zero hR (ae_infinite hR hφ.injective hφ.measurable hc1 h2)) hint' hc₀ (h1.del hR hZ hZ0) hc0 hc1
    (h2.del hR hZ hZ0 hZm) (hm.cutOff hR hZ) (measurable_cutOff hZm hmm) (hJ.trans hu)
  rw [avg_congr hcost] at ha
  obtain ⟨h3, h4⟩ := hp.path.of_cutOff hp.odd.pos
  refine ⟨p, a, ⟨h3, hp.odd, ?_, ?_⟩, ha, fun i hi => hNZ _ (h4 i hi)⟩
  · have := hp.left; rwa [cutOff_of_notMem (h4 0 (Nat.zero_le a))] at this
  · have := hp.right; rwa [cutOff_of_notMem (h4 a le_rfl)] at this

/-- **Bounded degree.** If all degrees are at most `d`, then the bound `L_J` is at most `C₃ (1 + d)³ (J + b + 1)²`. -/
theorem pathBound_le (hG : IsGivenBy G μ h) (hfin : ∀ x, (G.neighborSet x).Finite) {d : ℕ} (hd : ∀ x, deg G x ≤ d) {c₀ c : ℝ}
    (hc₀ : 0 < c₀) (hc1 : c < 1) (J : ℕ) : pathBound μ G c c₀ J ≤ constThree c c₀ * (1 + d) ^ 3 * (J + shift c + 1) ^ 2 := by
  have hR := hG.isGraph hfin
  have h1 : ∀ j, avg μ (cost G) j ≤ 1 + d := fun j => by
    have := avg_le (μ := μ) (measurable_cost hR) (d := 1 + d) (fun x => Nat.add_le_add_left (hd x) 1) j
    exact_mod_cast this
  have h0 : ∀ j, 0 ≤ avg μ (cost G) j := avg_nonneg
  have h2 : sumP μ G c J ≤ (J + shift c + 1) * (1 + d) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => h1 j).trans (le_of_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul]; push_cast; rfl
  have h3 : sumR μ G c J ≤ (J + shift c + 1) * (1 + d) ^ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => pow_le_pow_left₀ (h0 j) (h1 j) 2).trans (le_of_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul]; push_cast; rfl
  have h4 : 0 ≤ constThree c c₀ := by
    rw [constThree]
    have := constTwo_nonneg (c₀ := c₀) hc1
    have := one_le_constOne hc₀ hc1
    positivity
  have h5 : 0 ≤ sumR μ G c J := Finset.sum_nonneg fun j _ => by positivity
  calc pathBound μ G c c₀ J ≤ constThree c c₀ * ((J + shift c + 1) * (1 + d)) * ((J + shift c + 1) * (1 + d) ^ 2) := by
        rw [pathBound]; gcongr
    _ = _ := by ring

/-- **The bound `O(log² (2 / u))`.** If all degrees are at most `d`, then a Borel matching that leaves a set of measure `u > 0` uncovered has an
augmenting path whose length is at most a constant times `log₂² (2 / u)`. The constant depends only on `d`, `c` and `c₀`. -/
theorem short_path_log (hG : IsGivenBy G μ h) (hfin : ∀ x, (G.neighborSet x).Finite) {d : ℕ} (hd : ∀ x, deg G x ≤ d) {c₀ c : ℝ}
    (hc₀ : 0 < c₀) (h1 : Expands μ G c₀) (hc0 : 0 ≤ c) (hc1 : c < 1) (h2 : StrictTutte μ G c) (hm : IsMatching G m) (hmm : Measurable m)
    (hu : 0 < μ.real {x | m x = x}) :
    ∃ p a, IsAugmenting G m p a ∧
      (a : ℝ) ≤ constThree c c₀ * (1 + d) ^ 3 * (shift c + 2) ^ 2 * Real.logb 2 (2 / μ.real {x | m x = x}) ^ 2 := by
  set u := μ.real {x | m x = x} with hudef
  have hu1 : u ≤ 1 := measureReal_le_one
  have h3 : 0 ≤ Real.logb 2 (1 / u) := Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ hu]; linarith)
  have h4 : Real.logb 2 (2 / u) = 1 + Real.logb 2 (1 / u) := by
    rw [show 2 / u = 2 * (1 / u) by ring, Real.logb_mul two_ne_zero (by positivity), Real.logb_self_eq_one one_lt_two]
  -- the number `J = ⌈log₂ (1 / u)⌉`
  set J := ⌈Real.logb 2 (1 / u)⌉₊ with hJ
  have h5 : (2 ^ J : ℝ)⁻¹ ≤ u := by
    rw [inv_le_comm₀ (by positivity) hu, ← one_div, ← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow one_lt_two (by positivity)]
    exact Nat.le_ceil _
  have hint : ∫⁻ x, (deg G x : ℝ≥0∞) ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := (d : ℝ≥0∞)) (ENNReal.natCast_ne_top d) ((lintegral_mono (g := fun _ => (d : ℝ≥0∞)) fun x => ?_).trans ?_)
    · change ((deg G x : ℕ) : ℝ≥0∞) ≤ (d : ℝ≥0∞)
      exact_mod_cast hd x
    · rw [lintegral_const, measure_univ, mul_one]
  obtain ⟨p, a, hp, ha, -⟩ := proposition8 hG hfin hint hc₀ h1 hc0 hc1 h2 hm hmm h5 (measure_empty (μ := μ))
  refine ⟨p, a, hp, ha.trans ((pathBound_le hG hfin hd hc₀ hc1 J).trans ?_)⟩
  have h6 : (J : ℝ) ≤ Real.logb 2 (2 / u) := by rw [h4, add_comm]; exact (Nat.ceil_lt_add_one h3).le
  have h7 : (0 : ℝ) ≤ shift c := Nat.cast_nonneg _
  have h8 : (J : ℝ) + shift c + 1 ≤ (shift c + 2) * Real.logb 2 (2 / u) := by nlinarith
  have h9 : 0 ≤ constThree c c₀ := by
    rw [constThree]
    have := constTwo_nonneg (c₀ := c₀) hc1
    have := one_le_constOne hc₀ hc1
    positivity
  rw [mul_assoc (constThree c c₀ * (1 + d) ^ 3), ← mul_pow]
  gcongr

end Paper10
