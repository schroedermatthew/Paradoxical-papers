import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Paper 10: a subsequence that converges quickly (proof of Proposition 10, the limit set)

`A 0, A 1, …` are Borel sets whose measures tend to `a > 0` and that satisfy (27). There is a subsequence for which the measures of the
differences of consecutive sets are at most `2⁻ᵏ`.
-/

namespace Paper10

open MeasureTheory Set Function Filter
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {A : ℕ → Set X}

theorem symmDiff_triangle (i j k : ℕ) :
    μ.real (symmDiff (A i) (A k)) ≤ μ.real (symmDiff (A i) (A j)) + μ.real (symmDiff (A j) (A k)) := by
  refine (measureReal_mono (s₂ := symmDiff (A i) (A j) ∪ symmDiff (A j) (A k)) fun x hx => ?_).trans (measureReal_union_le _ _)
  by_cases h : x ∈ A j
  · rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [.inr (.inl ⟨h, h2⟩), .inl (.inr ⟨h, h2⟩)]
  · rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [.inl (.inl ⟨h1, h⟩), .inr (.inr ⟨h1, h⟩)]

/-- Sets with small pairwise intersections have a large union. -/
theorem le_measure_union (hA : ∀ i, MeasurableSet (A i)) {b c : ℝ} (F : Finset ℕ) (h1 : ∀ i ∈ F, b ≤ μ.real (A i))
    (h2 : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → μ.real (A i ∩ A j) ≤ c) :
    F.card * b - F.card * ((F.card : ℝ) - 1) / 2 * c ≤ μ.real (⋃ i ∈ F, A i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih =>
    have h3 := ih (fun j hj => h1 j (Finset.mem_insert_of_mem hj)) fun j hj k hk => h2 j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)
    have hUm : MeasurableSet (⋃ j ∈ F, A j) := F.measurableSet_biUnion fun j _ => hA j
    have h4 : μ.real (A i ∩ ⋃ j ∈ F, A j) ≤ F.card * c := by
      rw [inter_iUnion₂]
      refine (measureReal_biUnion_finset_le F _).trans ?_
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun j hj => h2 i (Finset.mem_insert_self i F) j (Finset.mem_insert_of_mem hj)
        fun h => hi (h ▸ hj)
    have h5 : μ.real (⋃ j ∈ insert i F, A j) = μ.real (A i) + μ.real (⋃ j ∈ F, A j) - μ.real (A i ∩ ⋃ j ∈ F, A j) := by
      rw [Finset.set_biUnion_insert]
      have := measureReal_union_add_inter (μ := μ) (s := A i) hUm (measure_ne_top _ _) (measure_ne_top _ _)
      linarith
    have h6 := h1 i (Finset.mem_insert_self i F)
    rw [h5, Finset.card_insert_of_notMem hi]
    push_cast
    linarith

variable {a : ℝ}

/-- One of the sets has distance less than `a / 4` from infinitely many others. -/
theorem exists_infinite_near (hA : ∀ i, MeasurableSet (A i)) (ha : 0 < a) (hlim : Tendsto (fun i => μ.real (A i)) atTop (𝓝 a))
    (h27 : ∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N, μ.real (A i ∩ A j) * μ.real (symmDiff (A i) (A j)) ≤ ε) :
    ∃ i, {j | μ.real (symmDiff (A i) (A j)) < a / 4}.Infinite := by
  classical
  by_contra hcon
  push Not at hcon
  -- `q` sets with pairwise distance at least `a / 4`
  obtain ⟨q, hq⟩ := exists_nat_gt (4 / a)
  have hq0 : (0 : ℝ) < q := lt_trans (by positivity) hq
  obtain ⟨N₁, hN₁⟩ := h27 (a / (2 * q) * (a / 4)) (by positivity)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hlim.eventually_const_lt (show a / 2 < a by linarith))
  have h1 : ∀ n : ℕ, ∃ F : Finset ℕ, F.card = n ∧ (∀ i ∈ F, max N₁ N₂ ≤ i) ∧
      ∀ i ∈ F, ∀ j ∈ F, i ≠ j → a / 4 ≤ μ.real (symmDiff (A i) (A j)) := by
    intro n
    induction n with
    | zero => exact ⟨∅, rfl, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨F, h2, h3, h4⟩ := ih
      have h5 : (⋃ i ∈ F, {j | μ.real (symmDiff (A i) (A j)) < a / 4}).Finite := F.finite_toSet.biUnion fun i _ => hcon i
      obtain ⟨j, hj⟩ := ((h5.union F.finite_toSet).union (finite_lt_nat (max N₁ N₂))).infinite_compl.nonempty
      simp only [mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists, mem_ofPred_eq, not_lt] at hj
      obtain ⟨⟨h6, h7⟩, h8⟩ := hj
      have h7' : j ∉ F := h7
      refine ⟨insert j F, by rw [Finset.card_insert_of_notMem h7', h2], ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hi
        exacts [h8, h3 i hi]
      · intro i hi k hk hne
        rcases Finset.mem_insert.1 hi with rfl | hi' <;> rcases Finset.mem_insert.1 hk with rfl | hk'
        · exact absurd rfl hne
        · rw [symmDiff_comm]; exact h6 k hk'
        · exact h6 i hi'
        · exact h4 i hi' k hk' hne
  obtain ⟨F, h2, h3, h4⟩ := h1 q
  have h5 := le_measure_union (μ := μ) hA (b := a / 2) (c := a / (2 * q)) F
    (fun i hi => (hN₂ i ((le_max_right _ _).trans (h3 i hi))).le) fun i hi j hj hne => by
      have h6 := hN₁ i ((le_max_left _ _).trans (h3 i hi)) j ((le_max_left _ _).trans (h3 j hj))
      have h7 := h4 i hi j hj hne
      have h8 : μ.real (A i ∩ A j) * (a / 4) ≤ a / (2 * q) * (a / 4) :=
        (mul_le_mul_of_nonneg_left h7 measureReal_nonneg).trans h6
      exact le_of_mul_le_mul_right h8 (by positivity)
  have h6 : μ.real (⋃ i ∈ F, A i) ≤ 1 := measureReal_le_one
  rw [h2] at h5
  have h7 : (q : ℝ) * (a / 2) - q * ((q : ℝ) - 1) / 2 * (a / (2 * q)) = q * a / 4 + a / 4 := by field_simp; ring
  rw [div_lt_iff₀ ha] at hq
  linarith

/-- **A subsequence with summable differences.** -/
theorem exists_fast (hA : ∀ i, MeasurableSet (A i)) (ha : 0 < a) (hlim : Tendsto (fun i => μ.real (A i)) atTop (𝓝 a))
    (h27 : ∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N, μ.real (A i ∩ A j) * μ.real (symmDiff (A i) (A j)) ≤ ε) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ k, μ.real (symmDiff (A (n k)) (A (n (k + 1)))) ≤ (1 / 2) ^ k := by
  obtain ⟨i₀, hI⟩ := exists_infinite_near hA ha hlim h27
  set I := {j | μ.real (symmDiff (A i₀) (A j)) < a / 4} with hIdef
  -- on this set of indices the sequence is a Cauchy sequence
  have h1 : ∀ k : ℕ, ∃ N, ∀ i ∈ I, ∀ j ∈ I, N ≤ i → N ≤ j → μ.real (symmDiff (A i) (A j)) ≤ (1 / 2) ^ k := by
    intro k
    obtain ⟨N₁, hN₁⟩ := h27 (a / 4 * (1 / 2) ^ k) (by positivity)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hlim.eventually_const_lt (show 3 * a / 4 < a by linarith))
    refine ⟨max N₁ N₂, fun i hi j hj hiN hjN => ?_⟩
    have h2 := hN₁ i ((le_max_left _ _).trans hiN) j ((le_max_left _ _).trans hjN)
    have h3 := hN₂ i ((le_max_right _ _).trans hiN)
    have h4 := symmDiff_triangle (μ := μ) (A := A) i i₀ j
    have h5 : μ.real (symmDiff (A i) (A i₀)) < a / 4 := by rw [symmDiff_comm]; exact hi
    have h6 : μ.real (symmDiff (A i₀) (A j)) < a / 4 := hj
    have h7 : μ.real (A i) ≤ μ.real (A i ∩ A j) + μ.real (symmDiff (A i) (A j)) :=
      (measureReal_mono (s₂ := A i ∩ A j ∪ symmDiff (A i) (A j)) fun x hx => by
        by_cases h : x ∈ A j
        exacts [.inl ⟨hx, h⟩, .inr (.inl ⟨hx, h⟩)]).trans (measureReal_union_le _ _)
    have h8 : a / 4 * μ.real (symmDiff (A i) (A j)) ≤ a / 4 * (1 / 2) ^ k := by
      refine le_trans ?_ h2
      gcongr
      linarith
    exact le_of_mul_le_mul_left h8 (by positivity)
  choose N hN using h1
  obtain ⟨n, hn, hP⟩ := extraction_forall_of_frequently (P := fun k j => j ∈ I ∧ N k ≤ j) fun k =>
    (Nat.frequently_atTop_iff_infinite.2 hI).and_eventually (eventually_ge_atTop (N k))
  exact ⟨n, hn, fun k => hN k _ (hP k).1 _ (hP (k + 1)).1 (hP k).2 ((hP k).2.trans (hn (Nat.lt_succ_self k)).le)⟩

end Paper10
