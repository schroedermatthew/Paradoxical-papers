import Paper10.Growth
import Paper10.Steps
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Paper 10: short augmenting paths (Proposition 8)

`short_path` is Proposition 8 under the assumption that the measure has no atoms, with the explicit constants `constTwo` and
`constThree`. The printed form, which allows the removal of a null set, is `proposition8` in the file `PropSeven`.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

variable {G : SimpleGraph X} {m : X → X} {n l k : ℕ} {φ : X → ℝ}

/-- There is no augmenting path of length at most `2k - 1` if and only if no unmatched point belongs to `O_k`. -/
theorem disjoint_od_iff : Disjoint {x | m x = x} (Od G m univ k) ↔ ∀ p a, IsAugmenting G m p a → 2 * k < a + 1 := by
  rw [Set.disjoint_left]
  constructor
  · intro h p a hp
    by_contra hcon
    refine h (a := p a) hp.right ⟨a, hp.odd, by omega, p 0, ?_, p, hp.path, rfl, rfl⟩
    rw [free_univ]; exact hp.left
  · rintro h x hx ⟨a, ha, hak, u, hu, p, hp, h1, h2⟩
    rw [free_univ] at hu
    have := h p a ⟨hp, ha, by rw [h1]; exact hu, by rw [h2]; exact hx⟩
    omega

/-- The constant `C₂` in the proof of Proposition 8. The number `h` of the paper is `1 - c`. -/
noncomputable def constTwo (c c₀ : ℝ) : ℝ := 8 * max (64 / (1 - c)) ((1 + 64 / (1 - c)) / c₀)

/-- The constant `C₃` of Proposition 8. -/
noncomputable def constThree (c c₀ : ℝ) : ℝ := 2 * (4 + 4 * constTwo c c₀) * (3 + 2 * constOne c c₀)

/-- The integer `b = ⌈log₂ (32 / h)⌉` of Proposition 8. -/
noncomputable def shift (c : ℝ) : ℕ := ⌈Real.logb 2 (32 / (1 - c))⌉₊

variable {R : MPRel μ} [MeasurableEq X]

/-- The inequality `w ≤ C₂ v D_j` in the proof of Proposition 8. -/
theorem Stage.start_le [IsProbabilityMeasure μ] (St : Stage R G m n l φ) (hint : ∫⁻ x, (cost G x : ℝ≥0∞) ∂μ ≠ ∞) {c₀ c : ℝ}
    (hc₀ : 0 < c₀) (hexp : Expands μ G c₀) (hc1 : c < 1) {δ : ℝ}
    (hδ : δ = μ.real (reached G m (n + (2 * l + 1)) \ reached G m n) + μ.real (Dbl G m univ (n + (2 * l + 1)) \ Dbl G m univ n))
    (h18 : (1 - c) * μ.real (Tail G m univ n) / 32 ≤ δ) {j : ℕ} (hj : δ ≤ (2 ^ j)⁻¹) :
    min (μ.real (reached G m n) + μ.real (Dbl G m univ n)) (2 - (μ.real (reached G m n) + μ.real (Dbl G m univ n))) ≤
      constTwo c c₀ * (2 ^ j)⁻¹ * avg μ (cost G) j := by
  have hH : 0 < 1 - c := by linarith
  set v : ℝ := (2 ^ j)⁻¹ with hv
  have hv0 : 0 < v := by positivity
  set D := avg μ (cost G) j with hD'
  have hD : 1 ≤ D := one_le_avg (measurable_cost St.graph) hint one_le_cost j
  set T := μ.real (Tail G m univ n) with hT
  set x := μ.real (reached G m n) with hx
  set y := μ.real (Dbl G m univ n) with hy
  have hξ : 0 ≤ μ.real (Dbl G m univ (n + (2 * l + 1)) \ Dbl G m univ n) := measureReal_nonneg
  have hTv : 2 * T ≤ 64 / (1 - c) * v := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hH]
    linarith
  have hsub : Dbl G m univ n ⊆ reached G m n := fun _ h => .inl h.1
  -- first, `x - y ≤ 2T`
  have h1 : x - y ≤ 2 * T := by
    rw [hx, hy, ← measureReal_sdiff hsub St.measurableSet_dbl]
    have h2 : reached G m n \ Dbl G m univ n ⊆ Tail G m univ n ∪ Head G m univ n := by
      rintro w ⟨h3 | h3, h4⟩
      · exact .inl ⟨h3, fun h5 => h4 ⟨h3, h5⟩⟩
      · exact .inr ⟨h3, fun h5 => h4 ⟨h5, h3⟩⟩
    have h3 := (measureReal_mono (μ := μ) h2).trans (measureReal_union_le _ _)
    linarith [St.tail_le.1]
  -- second, the edges that leave `X_n` or `B_n`
  set W := Head G m univ n ∪ Tail G m univ n ∪ (reached G m (n + 1) \ reached G m n) with hW
  have hWm : MeasurableSet W :=
    (St.measurableSet_head.union St.measurableSet_tail).union (St.measurableSet_reached.diff St.measurableSet_reached)
  have hWle : μ.real W ≤ (1 + 64 / (1 - c)) * v := by
    have h2 : μ.real W ≤ μ.real (Head G m univ n) + T + μ.real (reached G m (n + 1) \ reached G m n) :=
      (measureReal_union_le _ _).trans (by gcongr; exact measureReal_union_le _ _)
    have h3 : μ.real (reached G m (n + 1) \ reached G m n) ≤ μ.real (reached G m (n + (2 * l + 1)) \ reached G m n) :=
      measureReal_mono (sdiff_subset_sdiff_left (union_subset_union (ev_mono (by omega)) (od_mono (by omega))))
    linarith [St.tail_le.1]
  have hb : 1 ≤ 1 + 64 / (1 - c) := by have : 0 ≤ 64 / (1 - c) := by positivity
                                       linarith
  have hnew : ∀ a ∈ Ev G m univ n, ∀ z ∉ reached G m n, G.Adj a z → z ∈ W := fun a ha z hz h =>
    .inr ⟨.inr (mem_od_of_adj St.matching ha h hz), hz⟩
  have hX : c₀ * (x * (1 - x)) ≤ (1 + 64 / (1 - c)) * v * D := by
    refine expansion_bound St.graph hint hc₀.le hexp St.measurableSet_reached hWm (fun a ha z hz h => ?_) hb hWle
    by_cases h2 : a ∈ Ev G m univ n
    · exact .inr (hnew a h2 z hz h)
    · exact .inl (.inl (.inl ⟨ha.resolve_left h2, h2⟩))
  have hB : c₀ * (y * (1 - y)) ≤ (1 + 64 / (1 - c)) * v * D := by
    refine expansion_bound St.graph hint hc₀.le hexp St.measurableSet_dbl hWm (fun a ha z hz h => .inr ?_) hb hWle
    by_cases h2 : z ∈ reached G m n
    · rcases h2 with h2 | h2
      · exact .inl (.inr ⟨h2, fun h3 => hz ⟨h2, h3⟩⟩)
      · exact .inl (.inl ⟨h2, fun h3 => hz ⟨h3, h2⟩⟩)
    · exact hnew a ha.1 z h2 h
  have h2 := eighth_le_max (measureReal_nonneg : 0 ≤ y) (measureReal_mono hsub : y ≤ x) (measureReal_le_one : x ≤ 1)
  set C := max (64 / (1 - c)) ((1 + 64 / (1 - c)) / c₀) with hC
  have hvD : 0 ≤ v * D := by positivity
  have h3 : max (x - y) (max (x * (1 - x)) (y * (1 - y))) ≤ C * (v * D) := by
    refine max_le ?_ (max_le ?_ ?_)
    · calc x - y ≤ 64 / (1 - c) * v := h1.trans hTv
        _ ≤ 64 / (1 - c) * (v * D) := by gcongr; exact le_mul_of_one_le_right hv0.le hD
        _ ≤ C * (v * D) := by gcongr; exact le_max_left _ _
    · calc x * (1 - x) ≤ (1 + 64 / (1 - c)) / c₀ * (v * D) := by rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]; linarith
        _ ≤ C * (v * D) := by gcongr; exact le_max_right _ _
    · calc y * (1 - y) ≤ (1 + 64 / (1 - c)) / c₀ * (v * D) := by rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]; linarith
        _ ≤ C * (v * D) := by gcongr; exact le_max_right _ _
  have h4 := h2.trans h3
  rw [constTwo, ← hC]
  linarith

theorem constTwo_nonneg {c c₀ : ℝ} (hc : c < 1) : 0 ≤ constTwo c c₀ := by
  have : 0 < 1 - c := by linarith
  exact mul_nonneg (by norm_num) (le_max_of_le_left (by positivity))

theorem one_le_constOne {c c₀ : ℝ} (hc₀ : 0 < c₀) (hc : c < 1) : 1 ≤ constOne c c₀ := by
  have h1 : 0 < 1 - c := by linarith
  have h2 : 0 < constL c₀ := by rw [constL]; positivity
  rw [constOne]
  have h3 : 0 ≤ 3 * (8 * constL c₀ / (1 - c)) ^ 2 + 9 * (8 * constL c₀ / (1 - c)) := by positivity
  linarith

/-- The choice of `b`: `h v_J / 32 ≥ v_{J+b}`. -/
theorem shift_spec {c : ℝ} (hc : c < 1) (J : ℕ) : (2 ^ (J + shift c) : ℝ)⁻¹ ≤ (1 - c) * (2 ^ J)⁻¹ / 32 := by
  have h1 : 0 < 1 - c := by linarith
  have h2 : 32 / (1 - c) ≤ 2 ^ shift c := by
    have h3 : Real.logb 2 (32 / (1 - c)) ≤ (shift c : ℝ) := Nat.le_ceil _
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast] at h3
    exact h3
  have h3 : (2 ^ shift c : ℝ)⁻¹ ≤ (1 - c) / 32 := by
    rw [← inv_div]; exact inv_anti₀ (by positivity) h2
  rw [pow_add, mul_inv]
  calc (2 ^ J : ℝ)⁻¹ * (2 ^ shift c)⁻¹ ≤ (2 ^ J)⁻¹ * ((1 - c) / 32) := by gcongr
    _ = _ := by ring

theorem one_le_shift {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1) : 1 ≤ shift c := by
  have h1 : 0 < 1 - c := by linarith
  refine Nat.one_le_ceil_iff.2 (Real.logb_pos (by norm_num) ?_)
  rw [lt_div_iff₀ h1]; linarith

/-- Proposition 8 for a graph inside the relation `R`. -/
theorem short_path [IsProbabilityMeasure μ] (hG : R.IsGraph G) (hφ : Injective φ) (hφm : Measurable φ) (h0 : ∀ x, μ {x} = 0)
    (hint : ∫⁻ x, (cost G x : ℝ≥0∞) ∂μ ≠ ∞) {c₀ c : ℝ} (hc₀ : 0 < c₀) (hexp : Expands μ G c₀) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hT : StrictTutte μ G c) (hm : IsMatching G m) (hmm : Measurable m) {J : ℕ} (hJ : (2 ^ J)⁻¹ ≤ μ.real {x | m x = x}) :
    ∃ p a, IsAugmenting G m p a ∧ (a : ℝ) ≤ constThree c c₀ * (∑ j ∈ Finset.range (J + shift c + 1), avg μ (cost G) j) *
      ∑ j ∈ Finset.range (J + shift c + 1), avg μ (cost G) j ^ 2 := by
  set D := avg μ (cost G) with hD
  have hD1 : ∀ j, 1 ≤ D j := one_le_avg (measurable_cost hG) hint one_le_cost
  set P := ∑ j ∈ Finset.range (J + shift c + 1), D j with hP
  set Q := ∑ j ∈ Finset.range (J + shift c + 1), D j ^ 2 with hQ
  have hC₁ : 1 ≤ constOne c c₀ := one_le_constOne hc₀ hc1
  have hC₂ : 0 ≤ constTwo c c₀ := constTwo_nonneg hc1
  have hb := one_le_shift hc0 hc1
  have hP1 : 1 ≤ P := (hD1 0).trans (Finset.single_le_sum (f := D) (fun j _ => by linarith [hD1 j]) (Finset.mem_range.2 (by omega)))
  have hQ1 : 1 ≤ Q := (one_le_pow₀ (hD1 0)).trans
    (Finset.single_le_sum (f := fun j => D j ^ 2) (fun j _ => by positivity) (Finset.mem_range.2 (by omega)))
  -- the duration `τ = 2l + 1` of one step
  set l := 1 + ⌊constOne c c₀ * ∑ j ∈ Finset.range (J + 2), D j ^ 2⌋₊ with hl
  have hQ2 : ∑ j ∈ Finset.range (J + 2), D j ^ 2 ≤ Q := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.2 (by omega)) fun j _ _ => by positivity
  have hS0 : 0 ≤ ∑ j ∈ Finset.range (J + 2), D j ^ 2 := Finset.sum_nonneg fun j _ => by positivity
  have hl1 : constOne c c₀ * ∑ j ∈ Finset.range (J + 2), D j ^ 2 < l := by
    rw [hl]; push_cast; linarith [Nat.lt_floor_add_one (constOne c c₀ * ∑ j ∈ Finset.range (J + 2), D j ^ 2)]
  have hτ : ((2 * l + 1 : ℕ) : ℝ) ≤ (3 + 2 * constOne c c₀) * Q := by
    have h1 : (l : ℝ) ≤ 1 + constOne c c₀ * ∑ j ∈ Finset.range (J + 2), D j ^ 2 := by
      rw [hl]; push_cast; gcongr; exact Nat.floor_le (by positivity)
    have h2 : constOne c c₀ * ∑ j ∈ Finset.range (J + 2), D j ^ 2 ≤ constOne c c₀ * Q := by gcongr
    push_cast
    linarith
  -- the number `N` of steps
  set N := ⌊1 + (2 + 4 * constTwo c c₀) * P⌋₊ + 1 with hN
  have hN1 : 1 + (2 + 4 * constTwo c c₀) * P < N := by rw [hN]; push_cast; exact Nat.lt_floor_add_one _
  have hN2 : (N : ℝ) ≤ (4 + 4 * constTwo c c₀) * P := by
    have h1 : ((⌊1 + (2 + 4 * constTwo c c₀) * P⌋₊ : ℕ) : ℝ) ≤ 1 + (2 + 4 * constTwo c c₀) * P := Nat.floor_le (by positivity)
    rw [hN]; push_cast; linarith
  by_contra hcon
  push Not at hcon
  have hfree : Disjoint {x | m x = x} (Od G m univ (N * (2 * l + 1))) := by
    refine disjoint_od_iff.2 fun p a hp => ?_
    by_contra h
    have h1 : (a : ℝ) ≤ 2 * (N * (2 * l + 1 : ℕ)) := by
      have : a ≤ 2 * (N * (2 * l + 1)) := by omega
      exact_mod_cast this
    have h2 : (N : ℝ) * (2 * l + 1 : ℕ) ≤ (4 + 4 * constTwo c c₀) * P * ((3 + 2 * constOne c c₀) * Q) := by gcongr
    have h3 := hcon p a hp
    rw [constThree] at h3
    linarith
  have St : ∀ i < N, Stage R G m (i * (2 * l + 1)) l φ := fun i hi =>
    ⟨hG, hm, hmm, hfree.mono_right (od_mono (by
      calc i * (2 * l + 1) + (2 * l + 1) = (i + 1) * (2 * l + 1) := by ring
        _ ≤ N * (2 * l + 1) := Nat.mul_le_mul_right _ hi)), hφ, hφm⟩
  let σ : ℕ → ℝ := fun i => μ.real (reached G m (i * (2 * l + 1))) + μ.real (Dbl G m univ (i * (2 * l + 1)))
  have hmono : ∀ {i i' : ℕ}, i ≤ i' → i * (2 * l + 1) ≤ i' * (2 * l + 1) := fun h => Nat.mul_le_mul_right _ h
  have hreach : ∀ {a a' : ℕ}, a ≤ a' → reached G m a ⊆ reached G m a' := fun h => union_subset_union (ev_mono h) (od_mono h)
  have hσ : Monotone σ := fun i i' h => add_le_add (measureReal_mono (hreach (hmono h))) (measureReal_mono (dbl_mono (hmono h)))
  have hstep : ∀ i < N, σ (i + 1) - σ i = μ.real (reached G m (i * (2 * l + 1) + (2 * l + 1)) \ reached G m (i * (2 * l + 1))) +
      μ.real (Dbl G m univ (i * (2 * l + 1) + (2 * l + 1)) \ Dbl G m univ (i * (2 * l + 1))) := by
    intro i hi
    rw [measureReal_sdiff (hreach (by omega)) (St i hi).measurableSet_reached,
      measureReal_sdiff (dbl_mono (by omega)) (St i hi).measurableSet_dbl]
    simp only [σ]
    rw [show (i + 1) * (2 * l + 1) = i * (2 * l + 1) + (2 * l + 1) by ring]
    ring
  have h18 : ∀ i < N, (1 - c) * μ.real (Tail G m univ (i * (2 * l + 1))) / 32 ≤ σ (i + 1) - σ i := fun i hi => by
    rw [hstep i hi]
    exact (St i hi).growth hint h0 hc₀ hexp hc0 hc1 hT hJ hl1
  have h1 := count_steps (N := N) (K := J + shift c) hσ (fun i => by positivity)
    (fun i => by linarith [measureReal_le_one (μ := μ) (s := reached G m (i * (2 * l + 1))),
      measureReal_le_one (μ := μ) (s := Dbl G m univ (i * (2 * l + 1)))]) hD1 hC₂
    (fun i hi => (shift_spec hc1 J).trans (le_trans (by gcongr; exact hJ.trans (St i hi).unmatched_le) (h18 i hi)))
    (fun i hi j hj => (St i hi).start_le hint hc₀ hexp hc1 (hstep i hi) (h18 i hi) hj)
  exact absurd h1 (not_le.2 hN1)

end Paper10
