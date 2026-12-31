import Paper10.LimitSet

/-!
# Paper 10: the equality case (Proposition 10)

`exists_misses` gives the matchings `M_i` with formula (26), `formula27_limit` is formula (27), and `proposition10` is the printed
statement.
-/

namespace Paper10

open MeasureTheory Set Function Filter
open scoped ENNReal Topology

variable {X : Type*} {G : SimpleGraph X} {L : ℕ} [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} [StandardBorelSpace X] {φ : X → ℝ}
  [IsProbabilityMeasure μ] {η a : ℝ} {A : ℕ → Set X}

/-- The matchings `M_i` miss less and less. This follows from (26). -/
theorem exists_misses (hG : R.IsGraph G) (hφ : Injective φ) (hφm : Measurable φ) (hη : 0 ≤ η) (hgap : TutteGap μ G η)
    (hA : ∀ i, MeasurableSet (A i)) (hlim : Tendsto (fun i => μ.real (A i)) atTop (𝓝 a))
    (h1 : Tendsto (fun i => rest μ G L (A i)) atTop (𝓝 0))
    (h2 : Tendsto (fun i => (count μ (critComps G L (A i))).toReal) atTop (𝓝 a)) :
    ∃ M : ℕ → X → X, (∀ i, IsMatching G (M i) ∧ Measurable (M i)) ∧ Tendsto (fun i => μ.real {x | M i x = x}) atTop (𝓝 0) := by
  choose M hM hMm hmiss using fun i : ℕ => exists_matching_miss hG hφ hφm hη hgap (hA i) L (Nat.one_div_pos_of_nat (α := ℝ) (n := i))
  refine ⟨M, fun i => ⟨hM i, hMm i⟩, squeeze_zero (fun i => measureReal_nonneg) hmiss ?_⟩
  have h3 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using (h1.add ((hlim.sub h2).add h3)).add h3

/-- **Formula (27).** -/
theorem formula27_limit (hG : R.IsGraph G) (hφ : Injective φ) (hφm : Measurable φ) (hη : 0 < η) (hgap : TutteGap μ G η)
    (hA : ∀ i, MeasurableSet (A i)) (hL : 0 < L) (hlim : Tendsto (fun i => μ.real (A i)) atTop (𝓝 a))
    (h1 : Tendsto (fun i => rest μ G L (A i)) atTop (𝓝 0))
    (h2 : Tendsto (fun i => (count μ (critComps G L (A i))).toReal) atTop (𝓝 a)) :
    ∀ ε > 0, ∃ N, ∀ i ≥ N, ∀ j ≥ N, μ.real (A i ∩ A j) * μ.real (symmDiff (A i) (A j)) ≤ ε := by
  intro ε hε
  obtain ⟨M, hM, hmiss⟩ := exists_misses hG hφ hφm hη.le hgap hA hlim h1 h2
  obtain ⟨θ, hθ, hnbhd⟩ := small_neighborhood (μ := μ) hG (2 * L) (ε := η * ε) (by positivity)
  -- the bounds for the exceptional points
  have h3 : Tendsto (fun i => rest μ G L (A i) + (L + 2) * (μ.real (A i) - (count μ (critComps G L (A i))).toReal)) atTop (𝓝 0) := by
    simpa using h1.add ((hlim.sub h2).const_mul ((L : ℝ) + 2))
  have h4 : Tendsto (fun i => ((L : ℝ) + 2) * (2 * μ.real {x | M i x = x})) atTop (𝓝 0) := by
    simpa using (hmiss.const_mul 2).const_mul ((L : ℝ) + 2)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h3.eventually_lt_const (show 0 < θ / 4 by positivity)).and
    (h4.eventually_lt_const (show 0 < θ / 4 by positivity)))
  refine ⟨N, fun i hi j hj => ?_⟩
  have hexc : ∀ k ≥ N, μ.real (exceptional G L (A k) (M i)) ≤ θ / 2 := fun k hk => by
    have h5 := exceptional_le (L := L) hG hφ hφm (hA k) (hM i).1 (hM i).2
    have h6 := (hN k hk).1
    have h7 := (hN i hi).2
    linarith
  have hCi := isFam_critComps (L := L) hG hφ hφm (hA i)
  have hCj := isFam_critComps (L := L) hG hφ hφm (hA j)
  have h5 := formula27 hG hφ hφm hη.le hgap (hA i) (hA j) (hM i).1 (hM i).2 hL
  have h6 := hnbhd (exceptional G L (A i) (M i) ∪ exceptional G L (A j) (M i))
    ((measurableSet_exceptional hCi (hA i) (hM i).2).union (measurableSet_exceptional hCj (hA j) (hM i).2))
    ((measureReal_union_le _ _).trans (by linarith [hexc i hi, hexc j hj]))
  exact le_of_mul_le_mul_left (h5.trans h6) hη

/-- Proposition 10 for a graph inside the relation `R`. -/
theorem prop10_on (hG : R.IsGraph G) (h0 : ∀ x, μ {x} = 0) (hη : 0 < η) (hgap : TutteGap μ G η) (hno : ∀ c < 1, ¬StrictTutte μ G c) :
    (∃ A, MeasurableSet A ∧ 0 < μ A ∧ ∃ L : ℕ, omega μ G A = μ A ∧
      ∀ᵐ x ∂μ, x ∉ A → (comp G A x).Finite ∧ Odd (comp G A x).ncard ∧ (comp G A x).ncard ≤ L ∧ Critical G (comp G A x)) ∧
      ∃ m : X → X, IsMatching G m ∧ Measurable m ∧ ∀ᵐ x ∂μ, m x ≠ x := by
  obtain ⟨φ, hφe⟩ := exists_measurableEmbedding_real X
  have hφ := hφe.injective
  have hφm := hφe.measurable
  obtain ⟨a, ha, hsup, A, hA, hδ, hlim⟩ := exists_size hG hφ hφm h0 hη hgap hno
  obtain ⟨L, hL⟩ := exists_nat_gt (4 / (η * a))
  have hL0 : 0 < L := by
    have : (0 : ℝ) < L := lt_trans (by positivity) hL
    exact_mod_cast this
  obtain ⟨h1, h2⟩ := formula25 hG hφ hφm hη hgap ha hL hsup hA hδ hlim
  obtain ⟨n, hn, hfast⟩ := exists_fast hA ha hlim (formula27_limit hG hφ hφm hη hgap hA hL0 hlim h1 h2)
  -- almost every point belongs to finitely many of the differences
  let B : ℕ → Set X := fun k => A (n k)
  have hB : ∀ k, MeasurableSet (B k) := fun k => hA (n k)
  have hsum : ∑' k, μ (symmDiff (B k) (B (k + 1))) ≠ ∞ := by
    have h3 : Summable fun k : ℕ => (1 / 2 : ℝ) ^ k := summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine ne_top_of_le_ne_top h3.tsum_ofReal_ne_top (tsum_le_tsum fun k => ?_)
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 (hfast k)
  -- the limit set
  let C : Set X := {x | ∃ T, ∀ k, T ≤ k → x ∈ B k}
  have hC : MeasurableSet C :=
    (Measurable.exists fun T => Measurable.forall fun k => measurable_const.imp (hB k).mem).setOf
  have hconv : ∀ᵐ x ∂μ, ∀ᶠ k in atTop, x ∈ B k ↔ x ∈ C := by
    filter_upwards [ae_finite_setOfPred_mem hsum] with x hx
    obtain ⟨T, hT⟩ := hx.bddAbove
    have h3 : ∀ k ≥ T + 1, (x ∈ B k ↔ x ∈ B (T + 1)) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact Iff.rfl
      | succ k hk ih =>
        rw [← ih]
        have h4 : x ∉ symmDiff (B k) (B (k + 1)) := fun h => absurd (hT h) (by omega)
        by_cases h5 : x ∈ B k <;> by_cases h6 : x ∈ B (k + 1)
        · simp only [h5, h6]
        · exact absurd (.inl ⟨h5, h6⟩) h4
        · exact absurd (.inr ⟨h6, h5⟩) h4
        · simp only [h5, h6]
    filter_upwards [eventually_ge_atTop (T + 1)] with k hk
    constructor
    · exact fun h => ⟨T + 1, fun j hj => (h3 j hj).2 ((h3 k hk).1 h)⟩
    · rintro ⟨S, hS⟩
      exact (h3 k hk).2 ((h3 (max S (T + 1)) (le_max_right _ _)).1 (hS _ (le_max_left _ _)))
  obtain ⟨h3, h4, h5⟩ := tendsto_members (L := L) hG hφ hφm hB hC hconv
  have hCa : μ.real C = a := tendsto_nhds_unique h3 (hlim.comp hn.tendsto_atTop)
  have hrest : rest μ G L C = 0 := tendsto_nhds_unique h4 (h1.comp hn.tendsto_atTop)
  have hcount : (count μ (critComps G L C)).toReal = a := tendsto_nhds_unique h5 (h2.comp hn.tendsto_atTop)
  refine ⟨⟨C, hC, ?_, L, ?_, ?_⟩, exists_perfect_of_limit hG hφ hφm hη hgap hC ha hCa hcount hrest⟩
  · by_contra h6
    have h7 : μ.real C = 0 := by rw [measureReal_def, nonpos_iff_eq_zero.1 (not_lt.1 h6)]; rfl
    linarith
  · obtain ⟨h6, h7⟩ := count_crit hG hφ hφm hC L
    rw [hrest, hcount] at h6
    rw [hcount] at h7
    refine (ENNReal.toReal_eq_toReal_iff' (omega_ne_top hG hC) (measure_ne_top _ _)).1 ?_
    change _ = μ.real C
    linarith
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 hrest)] with x hx hxC
    rw [mem_compl_iff, not_not] at hx
    obtain ⟨K, hK, hxK⟩ := hx.resolve_left hxC
    obtain ⟨-, rfl⟩ := mem_oddComps_iff hK.1.1 hxK
    obtain ⟨-, -, -, h6, h7⟩ := hK.1.1
    exact ⟨h6, h7, hK.1.2, hK.2⟩

/-- **Proposition 10 (the equality case).** Let `G` be a locally finite graph that is given by countably many maps. Suppose that `μ` has
no atoms, that (3) holds for some `η > 0`, and that (2) does not hold for any `c < 1`. Then there are a Borel set `A` of positive measure
and a number `L` such that `ω(A) = μ(A)`, and almost every point outside `A` lies in a component of `G - A` that has an odd number of at
most `L` vertices and satisfies (24). Moreover, `G` has a Borel matching that covers almost every vertex. -/
theorem proposition10 {h : ℕ → PartialEquiv X X} (hG : IsGivenBy G μ h) (hfin : ∀ x, (G.neighborSet x).Finite) (h0 : ∀ x, μ {x} = 0)
    (hη : 0 < η) (h3 : TutteGap μ G η) (h2 : ∀ c < 1, ¬StrictTutte μ G c) :
    (∃ A, MeasurableSet A ∧ 0 < μ A ∧ ∃ L : ℕ, omega μ G A = μ A ∧
      ∀ᵐ x ∂μ, x ∉ A → (comp G A x).Finite ∧ Odd (comp G A x).ncard ∧ (comp G A x).ncard ≤ L ∧ Critical G (comp G A x)) ∧
      ∃ m : X → X, IsMatching G m ∧ Measurable m ∧ ∀ᵐ x ∂μ, m x ≠ x :=
  prop10_on (hG.isGraph hfin) h0 hη h3 h2

end Paper10
