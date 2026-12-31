import Paper10.Counting

/-!
# Paper 10: counting the steps of the search (proof of Proposition 8)

This file contains only elementary inequalities. In the application `σ i = μ(X_n) + μ(B_n)` at the time `n = i τ`.
-/

namespace Paper10

open Finset

/-- If `0 ≤ y ≤ x ≤ 1`, then one of `x - y`, `x (1 - x)`, `y (1 - y)` is at least `min (x + y) (2 - (x + y)) / 8`. -/
theorem eighth_le_max {x y : ℝ} (h0 : 0 ≤ y) (hyx : y ≤ x) (h1 : x ≤ 1) :
    min (x + y) (2 - (x + y)) / 8 ≤ max (x - y) (max (x * (1 - x)) (y * (1 - y))) := by
  -- the case of a sum at most `1`
  have key : ∀ {x y : ℝ}, 0 ≤ y → y ≤ x → x ≤ 1 → x + y ≤ 1 → (x + y) / 8 ≤ x - y ∨ (x + y) / 8 ≤ x * (1 - x) := by
    intro x y h0 hyx h1 hs
    by_cases h : 3 * ((x + y) / 2) / 2 < x
    · left; linarith
    · right
      have h2 : x ≤ 3 / 4 := by linarith
      nlinarith
  rcases le_total (x + y) 1 with hs | hs
  · rw [min_eq_left (by linarith)]
    rcases key h0 hyx h1 hs with h | h
    · exact h.trans (le_max_left _ _)
    · exact h.trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [min_eq_right (by linarith)]
    rcases key (x := 1 - y) (y := 1 - x) (by linarith) (by linarith) (by linarith) (by linarith) with h | h
    · exact le_trans (by linarith) (le_max_left _ _)
    · refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
      linarith

/-- The starting values of steps with increments of at least `d` are separated by at least `d`. So an interval of length `M` contains
at most `1 + M / d` of them. -/
theorem card_starts_le {σ : ℕ → ℝ} (hσ : Monotone σ) {I : Finset ℕ} {α M d : ℝ} (hM : 0 ≤ M) (hd0 : 0 < d)
    (hd : ∀ i ∈ I, d ≤ σ (i + 1) - σ i) (h1 : ∀ i ∈ I, α ≤ σ i) (h2 : ∀ i ∈ I, σ i ≤ α + M) : (I.card : ℝ) ≤ 1 + M / d := by
  classical
  rcases I.eq_empty_or_nonempty with rfl | hne
  · rw [card_empty, Nat.cast_zero]; positivity
  have hmax := I.max'_mem hne
  have hmin := I.min'_mem hne
  set a := I.min' hne
  set b := I.max' hne
  have hab : a ≤ b := I.min'_le b hmax
  have h3 : (I.erase b).card * d ≤ σ b - σ a := by
    calc (I.erase b).card * d = ∑ _i ∈ I.erase b, d := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ I.erase b, (σ (i + 1) - σ i) := sum_le_sum fun i hi => hd i (mem_of_mem_erase hi)
      _ ≤ ∑ i ∈ Ico a b, (σ (i + 1) - σ i) := by
          refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => sub_nonneg.2 (hσ (Nat.le_succ i))
          obtain ⟨h4, h5⟩ := mem_erase.1 hi
          exact mem_Ico.2 ⟨I.min'_le i h5, lt_of_le_of_ne (I.le_max' i h5) h4⟩
      _ = σ b - σ a := sum_Ico_sub σ hab
  have h4 : ((I.erase b).card : ℝ) + 1 = I.card := by exact_mod_cast card_erase_add_one hmax
  have h5 : ((I.erase b).card : ℝ) ≤ M / d := by
    rw [le_div_iff₀ hd0]
    linarith [h2 b hmax, h1 a hmin]
  linarith

/-- The number of steps in the proof of Proposition 8. -/
theorem count_steps {N K : ℕ} {σ : ℕ → ℝ} (hσ : Monotone σ) (h0 : ∀ i, 0 ≤ σ i) (h2 : ∀ i, σ i ≤ 2) {D : ℕ → ℝ} (hD : ∀ j, 1 ≤ D j)
    {C₂ : ℝ} (hC : 0 ≤ C₂) (hlow : ∀ i < N, (2 ^ K : ℝ)⁻¹ ≤ σ (i + 1) - σ i)
    (hw : ∀ i < N, ∀ j, σ (i + 1) - σ i ≤ (2 ^ j)⁻¹ → min (σ i) (2 - σ i) ≤ C₂ * (2 ^ j)⁻¹ * D j) :
    (N : ℝ) ≤ 1 + (2 + 4 * C₂) * ∑ j ∈ range (K + 1), D j := by
  classical
  -- at most one increment is larger than `1`
  set I₀ := (range N).filter fun i => 1 < σ (i + 1) - σ i with hI₀
  have h3 : (I₀.card : ℝ) ≤ 1 := by
    by_contra h
    have h4 : 2 ≤ I₀.card := by
      by_contra h'
      exact h (by exact_mod_cast (by omega : I₀.card ≤ 1))
    have hne : I₀.Nonempty := card_pos.1 (by omega)
    have h5 : ∑ _i ∈ I₀, (1 : ℝ) < ∑ i ∈ I₀, (σ (i + 1) - σ i) := sum_lt_sum_of_nonempty hne fun i hi => (mem_filter.1 hi).2
    have h6 := sum_increase_le hσ (h0 0) (I := I₀) (M := N) fun i hi => mem_range.1 (mem_filter.1 hi).1
    rw [sum_const, nsmul_eq_mul, mul_one] at h5
    have h7 : (2 : ℝ) ≤ I₀.card := by exact_mod_cast h4
    linarith [h2 N]
  -- the groups of the other steps
  let I : ℕ → Finset ℕ := fun j => (range N).filter fun i => (2 ^ j : ℝ)⁻¹ / 2 < σ (i + 1) - σ i ∧ σ (i + 1) - σ i ≤ (2 ^ j)⁻¹
  have h4 : ∀ j, ((I j).card : ℝ) ≤ 2 + 4 * C₂ * D j := by
    intro j
    have hv : (0 : ℝ) < (2 ^ j)⁻¹ := by positivity
    have hM : 0 ≤ C₂ * (2 ^ j)⁻¹ * D j := mul_nonneg (by positivity) (by linarith [hD j])
    have h5 : C₂ * (2 ^ j)⁻¹ * D j / ((2 ^ j)⁻¹ / 2) = 2 * C₂ * D j := by field_simp
    have h6 : (((I j).filter fun i => σ i ≤ C₂ * (2 ^ j)⁻¹ * D j).card : ℝ) ≤ 1 + 2 * C₂ * D j := by
      rw [← h5]
      exact card_starts_le hσ (α := 0) hM (by positivity) (fun i hi => (mem_filter.1 (mem_filter.1 hi).1).2.1.le) (fun i _ => h0 i)
        fun i hi => by rw [zero_add]; exact (mem_filter.1 hi).2
    have h7 : (((I j).filter fun i => ¬σ i ≤ C₂ * (2 ^ j)⁻¹ * D j).card : ℝ) ≤ 1 + 2 * C₂ * D j := by
      rw [← h5]
      refine card_starts_le hσ (α := 2 - C₂ * (2 ^ j)⁻¹ * D j) hM (by positivity)
        (fun i hi => (mem_filter.1 (mem_filter.1 hi).1).2.1.le) (fun i hi => ?_) fun i _ => by linarith [h2 i]
      obtain ⟨h8, h9⟩ := mem_filter.1 hi
      obtain ⟨h10, h11⟩ := mem_filter.1 h8
      rcases min_le_iff.1 (hw i (mem_range.1 h10) j h11.2) with h12 | h12
      · exact absurd h12 h9
      · linarith
    have h8 : ((I j).card : ℝ) = ((I j).filter fun i => σ i ≤ C₂ * (2 ^ j)⁻¹ * D j).card +
        ((I j).filter fun i => ¬σ i ≤ C₂ * (2 ^ j)⁻¹ * D j).card := by
      exact_mod_cast (card_filter_add_card_filter_not _).symm
    linarith
  have h5 : range N ⊆ I₀ ∪ (range (K + 1)).biUnion I := by
    intro i hi
    by_cases h : 1 < σ (i + 1) - σ i
    · exact mem_union_left _ (mem_filter.2 ⟨hi, h⟩)
    refine mem_union_right _ (mem_biUnion.2 ?_)
    have h6 : (2 ^ (K + 1) : ℝ)⁻¹ < σ (i + 1) - σ i := by
      refine lt_of_lt_of_le ?_ (hlow i (mem_range.1 hi))
      rw [pow_succ, mul_inv]
      have : (0 : ℝ) < (2 ^ K)⁻¹ := by positivity
      linarith
    have h7 : ∃ j, (2 ^ (j + 1) : ℝ)⁻¹ < σ (i + 1) - σ i := ⟨K, h6⟩
    refine ⟨Nat.find h7, mem_range.2 (Nat.lt_succ_of_le (Nat.find_min' h7 h6)), mem_filter.2 ⟨hi, ?_, ?_⟩⟩
    · have := Nat.find_spec h7
      rwa [pow_succ, mul_inv] at this
    · by_cases h8 : Nat.find h7 = 0
      · rw [h8, pow_zero, inv_one]; exact not_lt.1 h
      · have := Nat.find_min h7 (Nat.sub_one_lt h8)
        rw [not_lt, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h8)] at this
        exact this
  have h6 : (N : ℝ) ≤ I₀.card + ∑ j ∈ range (K + 1), ((I j).card : ℝ) := by
    have h7 := (card_le_card h5).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
    rw [card_range] at h7
    exact_mod_cast h7
  have h7 : ∑ j ∈ range (K + 1), ((I j).card : ℝ) ≤ (2 + 4 * C₂) * ∑ j ∈ range (K + 1), D j := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => (h4 j).trans ?_
    linarith [hD j]
  linarith

end Paper10
