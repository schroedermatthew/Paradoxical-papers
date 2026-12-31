import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Paper 10: counting the indices of a group (proof of Proposition 7)

This file contains only finite sums of real numbers. In the application `C k = μ(𝒞_k)`, `b k = μ(ℬ_k)` and `A k = μ(𝒯_k)`, the
hypothesis `h16` is Lemma 6 and `h19` is formula (19).
-/

namespace Paper10

open Finset

/-- The increases of a monotone sequence over any set of indices below `M` add up to at most the value at `M`. -/
theorem sum_increase_le {C : ℕ → ℝ} (hC : Monotone C) (h0 : 0 ≤ C 0) {I : Finset ℕ} {M : ℕ} (hI : ∀ k ∈ I, k < M) :
    ∑ k ∈ I, (C (k + 1) - C k) ≤ C M := by
  calc ∑ k ∈ I, (C (k + 1) - C k) ≤ ∑ k ∈ range M, (C (k + 1) - C k) :=
        sum_le_sum_of_subset_of_nonneg (fun k hk => mem_range.2 (hI k hk)) fun k _ _ => sub_nonneg.2 (hC (Nat.le_succ k))
    _ = C M - C 0 := sum_range_sub C M
    _ ≤ C M := by linarith

/-- Every increase `b (i + 1) - b i` is counted at most `s + 1` times in the sum of the differences `b (k + s + 1) - b k`. -/
theorem sum_window_le {b : ℕ → ℝ} (hb : Monotone b) (h0 : ∀ k, 0 ≤ b k) {I : Finset ℕ} {m s : ℕ} (hI : ∀ k ∈ I, k + s ≤ m) :
    ∑ k ∈ I, (b (k + s + 1) - b k) ≤ (s + 1) * b (m + 1) := by
  have h1 : ∀ k, b (k + s + 1) - b k = ∑ i ∈ range (s + 1), (b (k + i + 1) - b (k + i)) := fun k => by
    have := sum_range_sub (fun i => b (k + i)) (s + 1)
    simpa [add_assoc] using this.symm
  rw [sum_congr rfl fun k _ => h1 k, sum_comm]
  calc ∑ i ∈ range (s + 1), ∑ k ∈ I, (b (k + i + 1) - b (k + i)) ≤ ∑ _i ∈ range (s + 1), b (m + 1) := by
        refine sum_le_sum fun i hi => ?_
        have h2 : ∑ k ∈ I, (b (k + i + 1) - b (k + i)) = ∑ k ∈ I.map (addRightEmbedding i), (b (k + 1) - b k) := by
          rw [sum_map]; rfl
        rw [h2]
        refine sum_increase_le hb (h0 0) fun k hk => ?_
        obtain ⟨k, hk', rfl⟩ := mem_map.1 hk
        have h3 := hI k hk'
        have h4 := mem_range.1 hi
        change k + i < m + 1
        omega
    _ = (s + 1) * b (m + 1) := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- The number of indices of one group in the proof of Proposition 7. -/
theorem count_group {l : ℕ} {I : Finset ℕ} (hI : ∀ k ∈ I, k < l) {A C b : ℕ → ℝ} {H L v D δ : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    (hL : 1 ≤ L) (hv : 0 < v) (hD : 1 ≤ D) (hA : ∀ k, 0 ≤ A k) (hC : Monotone C) (hb : Monotone b) (hb0 : ∀ k, 0 ≤ b k) (hbC : ∀ k ≤ l, b k ≤ C k)
    (hvk : ∀ k ∈ I, v / 2 < A k + (C (k + 1) - C k)) (h19 : ∀ k ∈ I, C (k + 1) ≤ L * v * D)
    (hδ : ∀ k ∈ I, 2 * δ < H * A k / 8)
    (h16 : ∀ k ∈ I, ∀ s : ℕ, 1 ≤ s → k + s < l →
      H * A k ≤ 2 * δ + (C (k + 1) - C k) + 3 * (b (k + s + 1) - b k) + C (k + s) / s) :
    (I.card : ℝ) ≤ (3 * (8 * L / H) ^ 2 + 9 * (8 * L / H) + 1) * D ^ 2 := by
  classical
  set a := 8 * L / H with ha
  have ha0 : 0 < a := by positivity
  rcases I.eq_empty_or_nonempty with rfl | hne
  · rw [card_empty, Nat.cast_zero]; positivity
  -- the last index `m` and the delay `s`
  set m := I.max' hne with hm
  have hmI : m ∈ I := I.max'_mem hne
  have hml : m < l := hI m hmI
  set s := ⌈a * D⌉₊ with hs
  have hs1 : 1 ≤ s := Nat.one_le_ceil_iff.2 (by positivity)
  have hs2 : a * D ≤ s := Nat.le_ceil _
  have hs3 : (s : ℝ) ≤ a * D + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hC0 : ∀ k ≤ l, 0 ≤ C k := fun k hk => (hb0 k).trans (hbC k hk)
  have hCm : C (m + 1) ≤ L * v * D := h19 m hmI
  -- the remaining indices
  set I' := I.filter (fun k => k + s ≤ m) with hI'
  have h1 : ∀ k ∈ I', H * v / 8 ≤ 2 * (C (k + 1) - C k) + 3 * (b (k + s + 1) - b k) := by
    intro k hk
    obtain ⟨hkI, hks⟩ := mem_filter.1 hk
    have h2 := h16 k hkI s hs1 (by omega)
    have h3 : C (k + s) / s ≤ H * v / 8 := by
      have h4 : C (k + s) ≤ L * v * D := (hC (by omega)).trans hCm
      have h5 : (0 : ℝ) < s := by exact_mod_cast hs1
      rw [div_le_iff₀ h5]
      calc C (k + s) ≤ L * v * D := h4
        _ = H * v / 8 * (a * D) := by rw [ha]; field_simp
        _ ≤ H * v / 8 * s := by gcongr
    have h4 := hδ k hkI
    have h5 := hvk k hkI
    have h6 : 0 ≤ C (k + 1) - C k := sub_nonneg.2 (hC (Nat.le_succ k))
    have h7 : H * (v / 2) ≤ H * (A k + (C (k + 1) - C k)) := by gcongr
    have h8 : H * (C (k + 1) - C k) ≤ 1 * (C (k + 1) - C k) := by gcongr
    have h9 : 0 ≤ H * A k := mul_nonneg hH0.le (hA k)
    rw [mul_add] at h7
    linarith
  have h2 : I'.card * (H * v / 8) ≤ (2 + 3 * (s + 1)) * (L * v * D) := by
    have h3 : I'.card * (H * v / 8) ≤ ∑ k ∈ I', (2 * (C (k + 1) - C k) + 3 * (b (k + s + 1) - b k)) := by
      rw [← nsmul_eq_mul]; exact card_nsmul_le_sum _ _ _ h1
    have h4 : ∑ k ∈ I', (C (k + 1) - C k) ≤ C (m + 1) :=
      sum_increase_le hC (hC0 0 (Nat.zero_le l)) fun k hk => by have := (mem_filter.1 hk).2; omega
    have h5 : ∑ k ∈ I', (b (k + s + 1) - b k) ≤ (s + 1) * b (m + 1) := sum_window_le hb hb0 fun k hk => (mem_filter.1 hk).2
    have h6 : b (m + 1) ≤ L * v * D := (hbC _ hml).trans hCm
    have h7 : ((s : ℝ) + 1) * b (m + 1) ≤ (s + 1) * (L * v * D) := by gcongr
    rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h3
    linarith
  -- the omitted indices
  have h3 : (I.card : ℝ) ≤ s + I'.card := by
    have h4 : I ⊆ Ico (m + 1 - s) (m + 1) ∪ I' := by
      intro k hk
      have h5 : k ≤ m := I.le_max' k hk
      by_cases h6 : k + s ≤ m
      · exact mem_union_right _ (mem_filter.2 ⟨hk, h6⟩)
      · exact mem_union_left _ (mem_Ico.2 ⟨by omega, by omega⟩)
    have h5 : I.card ≤ s + I'.card := by
      refine (card_le_card h4).trans ((card_union_le _ _).trans ?_)
      rw [Nat.card_Ico]
      omega
    exact_mod_cast h5
  have h4 : (I'.card : ℝ) ≤ (5 + 3 * s) * (a * D) := by
    have h5 : (0 : ℝ) < H * v / 8 := by positivity
    refine le_of_mul_le_mul_right (h2.trans (le_of_eq ?_)) h5
    rw [ha]; field_simp; ring
  have h5 : (I.card : ℝ) ≤ 1 + 9 * (a * D) + 3 * (a * D) ^ 2 := by
    have h6 : (5 + 3 * (s : ℝ)) * (a * D) ≤ (5 + 3 * (a * D + 1)) * (a * D) := by gcongr
    nlinarith
  have h6 : D ≤ D ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h6 ha0.le, sq_nonneg a, one_le_pow₀ hD (n := 2)]

end Paper10
