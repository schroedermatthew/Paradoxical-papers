import Paper10.Atomless
import Paper10.Counting
import Paper10.Cuts
import Paper10.LemmaSix

/-!
# Paper 10: growth of the search (Proposition 7)

`Stage.growth` is Proposition 7 for the assumptions collected in `Stage`, with the explicit constant `C₁` below. The printed form is
`proposition7` in the file `PropSeven`.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The constant `L` of formula (19). -/
noncomputable def constL (c₀ : ℝ) : ℝ := 1 + 8 / c₀

/-- The constant `C₁` of Proposition 7. The number `h` of the paper is `1 - c`. -/
noncomputable def constOne (c c₀ : ℝ) : ℝ := 3 * (8 * constL c₀ / (1 - c)) ^ 2 + 9 * (8 * constL c₀ / (1 - c)) + 1

variable {G : SimpleGraph X} {m : X → X} {n l k : ℕ} {φ : X → ℝ} {x v w : X} {B : Set X}

namespace Stage

variable {R : MPRel μ} (St : Stage R G m n l φ)
include St

variable [MeasurableEq X]

/-- The union of the clusters of the points of `B` has the measure `∫_B |C_k(x)| dμ(x)`. -/
theorem measure_union_clus (hB : MeasurableSet B) :
    μ {v | ∃ x ∈ B, v ∈ clus G m n l φ k x} = ∫⁻ x in B, ((clus G m n l φ k x).encard : ℝ≥0∞) ∂μ :=
  R.measure_biUnion (St.measurable_clus k) (fun _ _ h => St.rel_clus h) (fun _ _ _ h h' => St.clus_unique h h') hB

/-- There is a union of whole clusters that has half the measure of the union of all clusters. -/
theorem exists_half [IsFiniteMeasure μ] (h0 : ∀ x, μ {x} = 0) (k : ℕ) : ∃ B, MeasurableSet B ∧
    μ.real {v | ∃ x ∈ B, v ∈ clus G m n l φ k x} = μ.real (allC G m n l φ k) / 2 :=
  R.exists_half_union St.inj St.measurable_order h0 (St.measurable_clus k) (fun _ _ h => St.rel_clus h)
    fun _ _ _ h h' => St.clus_unique h h'

/-- Formula (11) says that `𝒯_k` and `ℬ_k` are contained in the union of the clusters at time `k`. -/
theorem allT_subset (hk : k ≤ l) : allT G m n l φ k ⊆ allC G m n l φ k := fun v ⟨x, h⟩ =>
  ⟨x, by rw [St.clus_eq (St.mem_root (ev_subset h.1)) hk]; exact .inl (.inl h)⟩

theorem allB_subset (hk : k ≤ l) : allB G m n l φ k ⊆ allC G m n l φ k := fun v ⟨x, h⟩ =>
  ⟨x, by rw [St.clus_eq (St.mem_root (ev_subset h.1)) hk]; exact .inr h⟩

theorem allC_mono [IsFiniteMeasure μ] : Monotone fun k => μ.real (allC G m n l φ k) := fun _ _ h =>
  measureReal_mono fun _ ⟨x, hv⟩ => ⟨x, St.clus_mono h hv⟩

theorem allB_mono [IsFiniteMeasure μ] : Monotone fun k => μ.real (allB G m n l φ k) := fun _ _ h =>
  measureReal_mono fun _ ⟨x, hv⟩ => ⟨x, dbl_mono h hv⟩

omit [MeasurableEq X] in
/-- Every edge that leaves a union of whole clusters has an end in `H_n`, `ℋ_k` or `𝒩_k`. -/
theorem boundary (hk : k < l) : ∀ y ∈ {v | ∃ x ∈ B, v ∈ clus G m n l φ k x}, ∀ z ∉ {v | ∃ x ∈ B, v ∈ clus G m n l φ k x}, G.Adj y z →
    y ∈ Head G m univ n ∪ allH G m n l φ k ∪ newSet G m n l φ k ∨ z ∈ Head G m univ n ∪ allH G m n l φ k ∪ newSet G m n l φ k := by
  rintro y ⟨x, hxB, hy⟩ z hz hyz
  have hx := St.mem_root hy
  have hz' : z ∉ clus G m n l φ k x := fun h => hz ⟨x, hxB, h⟩
  by_cases h : y ∈ Ev G m (clus G m n l φ k x) k
  · exact .inr (St.adj_even_place hk h hyz hz')
  · -- an inner head
    rw [St.ev_clus hx hk.le] at h
    rw [St.clus_eq hx hk.le] at hy
    rcases hy with (h1 | h1) | h1
    · exact absurd h1.1 h
    · exact .inl (.inl (.inr ⟨x, h1⟩))
    · exact absurd h1.1 h

/-- Formula (19): the bound for the clusters of a group. -/
theorem clusters_le [IsProbabilityMeasure μ] (hint : ∫⁻ x, (cost G x : ℝ≥0∞) ∂μ ≠ ∞) (h0 : ∀ x, μ {x} = 0) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hexp : Expands μ G c₀) (hk : k < l) {j : ℕ}
    (hj : μ.real (allT G m n l φ k) + (μ.real (allC G m n l φ (k + 1)) - μ.real (allC G m n l φ k)) ≤ (2 ^ j)⁻¹)
    (hδ : 2 * (μ.real (reached G m (n + (2 * l + 1)) \ reached G m n) + μ.real (Dbl G m univ (n + (2 * l + 1)) \ Dbl G m univ n)) ≤
      μ.real (allT G m n l φ k)) :
    μ.real (allC G m n l φ (k + 1)) ≤ constL c₀ * (2 ^ j)⁻¹ * avg μ (cost G) j := by
  obtain ⟨B, hB, hhalf⟩ := St.exists_half h0 k
  set Y := {v | ∃ x ∈ B, v ∈ clus G m n l φ k x} with hY
  set W := Head G m univ n ∪ allH G m n l φ k ∪ newSet G m n l φ k with hW
  have hYm : MeasurableSet Y := R.measurableSet_exists (F := fun x => {v | x ∈ B ∧ v ∈ clus G m n l φ k x})
    ((hB.mem.comp measurable_fst).and (St.measurable_clus k)) fun _ _ h => St.rel_clus h.2
  have hWm : MeasurableSet W := (St.measurableSet_head.union St.measurableSet_allH).union St.measurableSet_newSet
  have hv : (0 : ℝ) < (2 ^ j)⁻¹ := by positivity
  have hD : 1 ≤ avg μ (cost G) j := one_le_avg (measurable_cost St.graph) hint one_le_cost j
  have h1 : μ.real W ≤ 2 * (2 ^ j)⁻¹ := by
    have h2 : μ.real W ≤ μ.real (Head G m univ n) + μ.real (allH G m n l φ k) + μ.real (newSet G m n l φ k) :=
      (measureReal_union_le _ _).trans (by gcongr; exact measureReal_union_le _ _)
    have h3 := St.tail_le
    have h4 := St.allT_eq (k := k)
    have h5 := St.newSet_le (k := k)
    have h6 : 0 ≤ μ.real (reached G m (n + (2 * l + 1)) \ reached G m n) := measureReal_nonneg
    have h7 : μ.real (allC G m n l φ k) ≤ μ.real (allC G m n l φ (k + 1)) := St.allC_mono (Nat.le_succ k)
    linarith
  have h2 := expansion_bound St.graph hint hc₀.le hexp hYm hWm (St.boundary hk) (by norm_num) h1
  rw [hhalf] at h2
  have h3 : μ.real (allC G m n l φ k) ≤ 1 := measureReal_le_one
  have h4 : 0 ≤ μ.real (allC G m n l φ k) := measureReal_nonneg
  have h5 : μ.real (allC G m n l φ (k + 1)) - μ.real (allC G m n l φ k) ≤ (2 ^ j)⁻¹ := by
    have : 0 ≤ μ.real (allT G m n l φ k) := measureReal_nonneg
    linarith
  -- the bound for the clusters at time `k`
  have h6 : μ.real (allC G m n l φ k) ≤ 8 / c₀ * ((2 ^ j)⁻¹ * avg μ (cost G) j) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]
    have h7 : c₀ * (μ.real (allC G m n l φ k) / 2 * (1 / 2)) ≤
        c₀ * (μ.real (allC G m n l φ k) / 2 * (1 - μ.real (allC G m n l φ k) / 2)) := by gcongr; linarith
    linarith
  have h7 : (2 ^ j : ℝ)⁻¹ ≤ (2 ^ j)⁻¹ * avg μ (cost G) j := le_mul_of_one_le_right hv.le hD
  rw [constL]
  linarith

/-- Proposition 7 for the assumptions collected in `Stage`. -/
theorem growth [IsProbabilityMeasure μ] (hint : ∫⁻ x, (cost G x : ℝ≥0∞) ∂μ ≠ ∞) (h0 : ∀ x, μ {x} = 0) {c₀ c : ℝ} (hc₀ : 0 < c₀)
    (hexp : Expands μ G c₀) (hc0 : 0 ≤ c) (hc1 : c < 1) (hT : StrictTutte μ G c) {J : ℕ} (hJ : (2 ^ J)⁻¹ ≤ μ.real {x | m x = x})
    (hl : constOne c c₀ * ∑ j ∈ Finset.range (J + 2), avg μ (cost G) j ^ 2 < l) :
    (1 - c) * μ.real (Tail G m univ n) / 32 ≤
      μ.real (reached G m (n + (2 * l + 1)) \ reached G m n) + μ.real (Dbl G m univ (n + (2 * l + 1)) \ Dbl G m univ n) := by
  by_contra hcon
  rw [not_le] at hcon
  set ξ := μ.real (reached G m (n + (2 * l + 1)) \ reached G m n) with hξ
  set β := μ.real (Dbl G m univ (n + (2 * l + 1)) \ Dbl G m univ n) with hβ
  set A : ℕ → ℝ := fun k => μ.real (allT G m n l φ k) with hA
  set C : ℕ → ℝ := fun k => μ.real (allC G m n l φ k) with hC
  set b : ℕ → ℝ := fun k => μ.real (allB G m n l φ k) with hb
  have hξ0 : 0 ≤ ξ := measureReal_nonneg
  have hβ0 : 0 ≤ β := measureReal_nonneg
  have hCm : Monotone C := St.allC_mono
  have hH : 0 < 1 - c := by linarith
  have hT0 : 0 < μ.real (Tail G m univ n) := lt_of_lt_of_le (by positivity) (hJ.trans St.unmatched_le)
  -- the sets `𝒯_k` are not small
  have h1 : ∀ k, μ.real (Tail G m univ n) / 2 < A k := by
    intro k
    have h2 := St.tail_le.2
    have h3 := St.allT_eq (k := k)
    have h4 : 0 ≤ μ.real (allH G m n l φ k) := measureReal_nonneg
    have h5 : (1 - c) * μ.real (Tail G m univ n) ≤ 1 * μ.real (Tail G m univ n) := by gcongr; linarith
    change _ < μ.real (allT G m n l φ k)
    linarith
  have h2 : ∀ k, 2 * (ξ + β) < (1 - c) * A k / 8 := by
    intro k
    have h3 := mul_lt_mul_of_pos_left (h1 k) hH
    linarith
  have h3 : ∀ k < l, A k + (C (k + 1) - C k) ≤ 1 := by
    intro k hk
    have h4 : A k ≤ C k := measureReal_mono (St.allT_subset hk.le)
    have h5 : C (k + 1) ≤ 1 := measureReal_le_one
    linarith
  -- the groups
  let I : ℕ → Finset ℕ := fun j => (Finset.range l).filter fun k =>
    (2 ^ j : ℝ)⁻¹ / 2 < A k + (C (k + 1) - C k) ∧ A k + (C (k + 1) - C k) ≤ (2 ^ j)⁻¹
  have h4 : ∀ j, ((I j).card : ℝ) ≤ constOne c c₀ * avg μ (cost G) j ^ 2 := by
    intro j
    refine count_group (l := l) (A := A) (C := C) (b := b) (v := (2 ^ j)⁻¹) (δ := ξ + β) (fun k hk => ?_) hH (by linarith) ?_ (by positivity)
      (one_le_avg (measurable_cost St.graph) hint one_le_cost j) (fun k => measureReal_nonneg) hCm St.allB_mono
      (fun k => measureReal_nonneg) (fun k hk => measureReal_mono (St.allB_subset hk)) (fun k hk => ?_) (fun k hk => ?_)
      (fun k _ => h2 k) (fun k hk s hs hks => ?_)
    · exact Finset.mem_range.1 (Finset.mem_filter.1 hk).1
    · rw [constL]; have : 0 ≤ 8 / c₀ := by positivity
      linarith
    · exact (Finset.mem_filter.1 hk).2.1
    · obtain ⟨h5, h6, h7⟩ := Finset.mem_filter.1 hk
      refine St.clusters_le hint h0 hc₀ hexp (Finset.mem_range.1 h5) h7 ?_
      have h8 := h2 k
      have h9 : (1 - c) * A k ≤ 1 * A k := by
        have : 0 ≤ A k := measureReal_nonneg
        gcongr; linarith
      have h10 : 0 ≤ A k := measureReal_nonneg
      change 2 * (ξ + β) ≤ A k
      linarith
    · have h5 := St.lemma6 hc0 hc1.le hT hs hks
      have h6 : μ.real (lateDbl G m n l φ k s) = b (k + s + 1) - b k :=
        measureReal_sdiff (fun _ ⟨x, hv⟩ => ⟨x, dbl_mono (by omega) hv⟩) St.measurableSet_allB
      rw [h6] at h5
      exact h5
  -- every index belongs to a group
  have h5 : Finset.range l ⊆ (Finset.range (J + 2)).biUnion I := by
    intro k hk
    have hkl := Finset.mem_range.1 hk
    set y := A k + (C (k + 1) - C k) with hy
    have h6 : (2 ^ (J + 1) : ℝ)⁻¹ < y := by
      have h7 : 0 ≤ C (k + 1) - C k := sub_nonneg.2 (hCm (Nat.le_succ k))
      have h8 := h1 k
      have h9 := hJ.trans St.unmatched_le
      rw [pow_succ, mul_inv]
      linarith
    -- the largest `j` with `y ≤ 2⁻ʲ`
    have h7 : ∃ j, (2 ^ (j + 1) : ℝ)⁻¹ < y := ⟨J, h6⟩
    classical
    refine Finset.mem_biUnion.2 ⟨Nat.find h7, Finset.mem_range.2 (lt_of_le_of_lt (Nat.find_min' h7 h6) (by omega)),
      Finset.mem_filter.2 ⟨hk, ?_, ?_⟩⟩
    · have := Nat.find_spec h7
      rwa [pow_succ, mul_inv] at this
    · by_cases h8 : Nat.find h7 = 0
      · rw [h8, pow_zero, inv_one]; exact h3 k hkl
      · have := Nat.find_min h7 (Nat.sub_one_lt h8)
        rw [not_lt, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h8)] at this
        exact this
  have h6 : (l : ℝ) ≤ ∑ j ∈ Finset.range (J + 2), ((I j).card : ℝ) := by
    have h7 := (Finset.card_le_card h5).trans Finset.card_biUnion_le
    rw [Finset.card_range] at h7
    exact_mod_cast h7
  have h7 : ∑ j ∈ Finset.range (J + 2), ((I j).card : ℝ) ≤ constOne c c₀ * ∑ j ∈ Finset.range (J + 2), avg μ (cost G) j ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => h4 j
  linarith

end Stage

end Paper10
