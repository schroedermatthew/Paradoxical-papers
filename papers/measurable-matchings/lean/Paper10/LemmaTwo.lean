import Paper10.Swap
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Logic.Equiv.List

/-!
# Paper 10: a sequence of matchings (Lemma 2)

`exists_limit` gives the limit of a sequence of matchings in which almost every point changes its partner only finitely often. In the
exceptional classes, which form a null set, the limit is the first matching. `exists_stage` is one stage of Lemma 2, and `lemma2` is the
lemma as printed.
-/

namespace Paper10

open MeasureTheory Set Function Filter
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} [MeasurableEq X] {G : SimpleGraph X} {φ : X → ℝ}

/-- The limit of a sequence of matchings. -/
theorem exists_limit (hG : R.IsGraph G) {M : ℕ → X → X} (hm : ∀ t, IsMatching G (M t)) (hmm : ∀ t, Measurable (M t)) {V : ℕ → Set X}
    (hV : ∀ t v, v ∉ V t → M (t + 1) v = M t v) (hsum : ∑' t, μ (V t) ≠ ∞) :
    ∃ L Z, IsMatching G L ∧ Measurable L ∧ MeasurableSet Z ∧ μ Z = 0 ∧ (∀ x y, R.r x y → x ∈ Z → y ∈ Z) ∧ (∀ v ∈ Z, L v = M 0 v) ∧
      ∀ v ∉ Z, ∃ T, ∀ t ≥ T, M t v = L v := by
  classical
  obtain ⟨Z, hZm, hZ0, hZ, hfin⟩ := R.exists_null (ae_finite_setOfPred_mem hsum)
  have h1 : ∀ v ∉ Z, ∃ T, ∀ t ≥ T, M t v = M T v := by
    intro v hv
    obtain ⟨T, hT⟩ := (hfin v hv).bddAbove
    refine ⟨T + 1, fun t ht => ?_⟩
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      rw [← ih]
      exact hV t v fun h => absurd (hT h) (by omega)
  choose! T hT using h1
  let L : X → X := fun v => if v ∈ Z then M 0 v else M (T v) v
  have hL1 : ∀ v ∈ Z, L v = M 0 v := fun v hv => ite_eq_left hv
  have hL2 : ∀ v ∉ Z, ∀ t ≥ T v, M t v = L v := fun v hv t ht => by
    rw [hT v hv t ht]; exact (ite_eq_right hv).symm
  have hLr : ∀ v, R.r v (L v) := fun v => by
    by_cases hv : v ∈ Z
    · rw [hL1 v hv]; exact (hm 0).rel hG v
    · rw [← hL2 v hv _ le_rfl]; exact (hm _).rel hG v
  have hL : IsMatching G L := by
    constructor
    · intro v
      by_cases hv : v ∈ Z
      · have h2 : L v ∈ Z := hZ _ _ (hLr v) hv
        rw [hL1 _ h2, hL1 v hv, (hm 0).invol]
      · have h2 : L v ∉ Z := fun h => hv (hZ _ _ (R.symm (hLr v)) h)
        obtain ⟨t, ht1, ht2⟩ : ∃ t, T v ≤ t ∧ T (L v) ≤ t := ⟨_, le_max_left _ _, le_max_right _ _⟩
        rw [← hL2 _ h2 t ht2, ← hL2 v hv t ht1]
        exact (hm t).invol v
    · intro v hne
      by_cases hv : v ∈ Z
      · rw [hL1 v hv] at hne ⊢; exact (hm 0).adj v hne
      · rw [← hL2 v hv _ le_rfl] at hne ⊢; exact (hm _).adj v hne
  refine ⟨L, Z, hL, R.measurable_of_graph hLr ?_, hZm, hZ0, hZ, hL1, fun v hv => ⟨T v, hL2 v hv⟩⟩
  -- the graph of the limit
  have h2 : (fun q : X × X => L q.1 = q.2) = fun q => (q.1 ∈ Z ∧ M 0 q.1 = q.2) ∨ (q.1 ∉ Z ∧ ∃ S, ∀ t, S ≤ t → M t q.1 = q.2) := by
    funext ⟨v, y⟩
    refine propext ?_
    by_cases hv : v ∈ Z
    · simp only [hL1 v hv, hv, true_and, not_true, false_and, or_false]
    · simp only [hv, false_and, not_false_iff, true_and, false_or]
      constructor
      · rintro rfl; exact ⟨T v, hL2 v hv⟩
      · rintro ⟨S, hS⟩
        rw [← hL2 v hv (max S (T v)) (le_max_right _ _)]
        exact hS _ (le_max_left _ _)
  rw [h2]
  have h3 : ∀ t, Measurable fun q : X × X => M t q.1 = q.2 := fun t => ((hmm t).comp measurable_fst).eq measurable_snd
  exact ((hZm.mem.comp measurable_fst).and (h3 0)).or ((hZm.mem.comp measurable_fst).not.and
    (Measurable.exists fun S => Measurable.forall fun t => measurable_const.imp (h3 t)))

/-- The set whose turn it is at the time `t`. Every set has its turn infinitely often. -/
def turnAt (t : ℕ) : ℕ × List (ℕ × ℚ × Bool) := (Encodable.decode (Nat.unpair t).1).getD (0, [])

theorem exists_turnAt (q : ℕ × List (ℕ × ℚ × Bool)) (T : ℕ) : ∃ t ≥ T, turnAt t = q := by
  refine ⟨Nat.pair (Encodable.encode q) T, Nat.right_le_pair _ _, ?_⟩
  rw [turnAt, Nat.unpair_pair, Encodable.encodek]; rfl

/-- The matchings inside one stage. At each time the used paths of the set whose turn it is are exchanged, if their length is at most
`2r - 1`. -/
noncomputable def inner (G : SimpleGraph X) (φ : X → ℝ) (r : ℕ) (m : X → X) : ℕ → X → X
  | 0 => m
  | t + 1 => if (turnAt t).1 + 1 ≤ 2 * r then swap G φ (inner G φ r m t) (turnAt t).1 (turnAt t).2 else inner G φ r m t

variable [IsFiniteMeasure μ]

/-- One stage of Lemma 2. All edges of the graph may lie in a set `W`. Then only the unmatched points of `W` count. -/
theorem exists_stage (hG : R.IsGraph G) (hφ : Injective φ) (hφm : Measurable φ) {W : Set X} (hW : ∀ x y, G.Adj x y → x ∈ W) (r : ℕ)
    {m : X → X} (hm : IsMatching G m) (hmm : Measurable m) : ∃ m' : X → X, IsMatching G m' ∧ Measurable m' ∧ (∀ v, m v ≠ v → m' v ≠ v) ∧
      (∃ Z, μ Z = 0 ∧ ∀ p a, IsAugmenting G m' p a → a + 1 ≤ 2 * r → p 0 ∈ Z) ∧
      μ {v | m' v ≠ m v} ≤ r * μ ({v | m v = v} ∩ W) := by
  classical
  set I := inner G φ r m with hI
  -- the points on the used paths and their ends at the time `t`
  let V : ℕ → Set X := fun t => if (turnAt t).1 + 1 ≤ 2 * r then onUsed G φ (I t) (turnAt t).1 (turnAt t).2 else ∅
  let E : ℕ → Set X := fun t => if (turnAt t).1 + 1 ≤ 2 * r then ends G φ (I t) (turnAt t).1 (turnAt t).2 else ∅
  have hstep : ∀ t, (turnAt t).1 + 1 ≤ 2 * r → I (t + 1) = swap G φ (I t) (turnAt t).1 (turnAt t).2 := fun t h => ite_eq_left h
  have hstep' : ∀ t, ¬(turnAt t).1 + 1 ≤ 2 * r → I (t + 1) = I t := fun t h => ite_eq_right h
  have hmat : ∀ t, IsMatching G (I t) ∧ Measurable (I t) := by
    intro t
    induction t with
    | zero => exact ⟨hm, hmm⟩
    | succ t ih =>
      by_cases h : (turnAt t).1 + 1 ≤ 2 * r
      · rw [hstep t h]; exact ⟨ih.1.swap, measurable_swap hG hφm ih.1 ih.2⟩
      · rw [hstep' t h]; exact ih
  have hV : ∀ t v, v ∉ V t → I (t + 1) v = I t v := by
    intro t v hv
    by_cases h : (turnAt t).1 + 1 ≤ 2 * r
    · rw [hstep t h]
      simp only [V, ite_eq_left h] at hv
      exact swap_of_notMem hv
    · rw [hstep' t h]
  have hcov1 : ∀ t v, I t v ≠ v → I (t + 1) v ≠ v := by
    intro t v hv
    by_cases h : v ∈ V t
    · by_cases h' : (turnAt t).1 + 1 ≤ 2 * r
      · simp only [V, ite_eq_left h'] at h
        rw [hstep t h']; exact swap_ne h
      · simp only [V, ite_eq_right h'] at h; exact absurd h (notMem_empty v)
    · rw [hV t v h]; exact hv
  have hcov : ∀ s t v, s ≤ t → I s v ≠ v → I t v ≠ v := by
    intro s t v hst hv
    induction t, hst using Nat.le_induction with
    | base => exact hv
    | succ t _ ih => exact hcov1 t v ih
  -- every point is an end of a used path at most once
  have hE1 : ∀ t v, v ∈ E t → I t v = v ∧ I (t + 1) v ≠ v := by
    intro t v hv
    by_cases h : (turnAt t).1 + 1 ≤ 2 * r
    · simp only [E, ite_eq_left h] at hv
      exact ⟨ends_subset hv, by rw [hstep t h]; exact swap_ne (ends_subset_onUsed hv)⟩
    · simp only [E, ite_eq_right h] at hv; exact absurd hv (notMem_empty v)
  have hEd : Pairwise (Disjoint on E) := by
    refine (pairwise_disjoint_on E).2 fun s t hst => Set.disjoint_left.2 fun v h1 h2 => ?_
    exact hcov (s + 1) t v hst (hE1 s v h1).2 (hE1 t v h2).1
  have hEm : ∀ t, MeasurableSet (E t) := fun t => by
    simp only [E]; split_ifs
    · exact measurableSet_ends hG hφm (hmat t).2
    · exact MeasurableSet.empty
  have hEs : ⋃ t, E t ⊆ {v | m v = v} ∩ W := by
    refine iUnion_subset fun t v hv => ⟨?_, ?_⟩
    · by_contra h
      exact hcov 0 t v (Nat.zero_le t) h (hE1 t v hv).1
    · simp only [E] at hv
      split_ifs at hv
      · exact ends_subset_of_edges hW hv
      · exact absurd hv (notMem_empty v)
  have hVE : ∀ t, μ (V t) ≤ r * μ (E t) := fun t => by
    simp only [V, E]; split_ifs with h
    · exact measure_onUsed_le hG hφm (hmat t).2 h
    · simp
  have hsum : ∑' t, μ (V t) ≤ r * μ ({v | m v = v} ∩ W) := by
    refine (tsum_le_tsum hVE).trans ?_
    rw [ENNReal.tsum_mul_left, ← measure_iUnion hEd hEm]
    gcongr
  obtain ⟨L, Z, hL, hLm, -, hZ0, hZ, hL1, hL2⟩ := exists_limit hG (fun t => (hmat t).1) (fun t => (hmat t).2) hV
    (ne_top_of_le_ne_top (by finiteness) hsum)
  refine ⟨L, hL, hLm, fun v hv => ?_, ⟨Z, hZ0, fun p a hp ha => ?_⟩, ?_⟩
  · by_cases h : v ∈ Z
    · rw [hL1 v h]; exact hv
    · obtain ⟨T, hT⟩ := hL2 v h
      rw [← hT T le_rfl]; exact hcov 0 T v (Nat.zero_le T) hv
  · -- an augmenting path would have been used
    by_contra hp0
    have hpZ : ∀ i ≤ a, p i ∉ Z := fun i hi h => hp0 (hZ _ _ (R.symm (hp.path.rel hG hi)) h)
    choose! T hT using fun i (hi : i ≤ a) => hL2 (p i) (hpZ i hi)
    obtain ⟨T₀, hT₀⟩ := ((finite_Iic a).image T).bddAbove
    have h1 : ∀ t ≥ T₀, ∀ i ≤ a, I t (p i) = L (p i) := fun t ht i hi => hT i hi t ((hT₀ (mem_image_of_mem T hi)).trans ht)
    obtain ⟨w, hw⟩ := exists_turn hφ hG.finite (p := p) (l := a) ⟨hp.path.inj, hp.path.adj⟩
    obtain ⟨t, ht, htt⟩ := exists_turnAt (a, w) T₀
    have h2 : IsAugmenting G (I t) p a := ⟨⟨hp.path.mem, hp.path.inj, hp.path.adj, fun i hi => by
      rw [h1 t ht i hi.le]; exact hp.path.alt i hi⟩, hp.odd, by rw [h1 t ht 0 (Nat.zero_le a)]; exact hp.left,
      by rw [h1 t ht a le_rfl]; exact hp.right⟩
    have h3 : (turnAt t).1 + 1 ≤ 2 * r := by rw [htt]; exact ha
    have h4 := h1 (t + 1) (by omega) 0 (Nat.zero_le a)
    rw [hstep t h3, htt, hp.left] at h4
    exact swap_ne ⟨p, ⟨hw, h2⟩, 0, Nat.zero_le a, rfl⟩ h4
  · refine le_trans (measure_mono fun v hv => ?_) ((measure_iUnion_le V).trans hsum)
    by_contra h
    refine hv ?_
    have h1 : ∀ t, I t v = m v := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => rw [hV t v fun h' => h (mem_iUnion.2 ⟨t, h'⟩), ih]
    by_cases h2 : v ∈ Z
    · exact hL1 v h2
    · obtain ⟨T, hT⟩ := hL2 v h2
      rw [← hT T le_rfl, h1]

/-- Lemma 2 for a graph inside the relation `R` all of whose edges lie in the set `W`. -/
theorem lemma2_on [StandardBorelSpace X] (hG : R.IsGraph G) {W : Set X} (hW : ∀ x y, G.Adj x y → x ∈ W) (r : ℕ → ℕ)
    (hr : ∀ i, 1 ≤ i → 1 ≤ r i) :
    ∃ M : ℕ → X → X, (∀ i, IsMatching G (M i) ∧ Measurable (M i)) ∧ (∀ v, M 0 v = v) ∧
      (∀ i, 1 ≤ i → (∀ v, M (i - 1) v ≠ v → M i v ≠ v) ∧
        ∃ Z, μ Z = 0 ∧ ∀ p a, IsAugmenting G (M i) p a → a + 1 ≤ 2 * r i → p 0 ∈ Z) ∧
      (∑' i, (r (i + 1) : ℝ≥0∞) * μ ({v | M i v = v} ∩ W) ≠ ∞ → ∃ m : X → X, IsMatching G m ∧ Measurable m ∧
        (∀ᵐ v ∂μ, ∃ I, ∀ i ≥ I, M i v = m v) ∧ ∀ᵐ v ∂μ, v ∈ W → m v ≠ v) := by
  classical
  obtain ⟨φ, hφ⟩ := exists_measurableEmbedding_real X
  choose F hF using fun (i : ℕ) (m : {m : X → X // IsMatching G m ∧ Measurable m}) =>
    exists_stage (μ := μ) hG hφ.injective hφ.measurable hW (r i) m.2.1 m.2.2
  let M : ℕ → {m : X → X // IsMatching G m ∧ Measurable m} := fun i => Nat.rec
    ⟨id, ⟨fun _ => rfl, fun _ h => absurd rfl h⟩, measurable_id⟩ (fun i m => ⟨F (i + 1) m, (hF (i + 1) m).1, (hF (i + 1) m).2.1⟩) i
  have hM : ∀ i, (M (i + 1)).1 = F (i + 1) (M i) := fun i => rfl
  have hcov1 : ∀ (i : ℕ) (v : X), (M i).1 v ≠ v → (M (i + 1)).1 v ≠ v := fun i v h => by
    rw [hM]; exact (hF (i + 1) (M i)).2.2.1 v h
  refine ⟨fun i => (M i).1, fun i => (M i).2, fun v => rfl, fun i hi => ?_, fun hsum => ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact ⟨fun v hv => hcov1 i v hv, (hF (i + 1) (M i)).2.2.2.1⟩
  · -- the points that change their partners
    let V : ℕ → Set X := fun i => {v | (M (i + 1)).1 v ≠ (M i).1 v}
    have hV : ∀ i, μ (V i) ≤ r (i + 1) * μ ({v | (M i).1 v = v} ∩ W) := fun i => (hF (i + 1) (M i)).2.2.2.2
    obtain ⟨L, Z, hL, hLm, -, hZ0, -, -, hL2⟩ := exists_limit hG (fun i => (M i).2.1) (fun i => (M i).2.2) (V := V)
      (fun i v hv => by_contra fun h => hv h) (ne_top_of_le_ne_top hsum (tsum_le_tsum hV))
    refine ⟨L, hL, hLm, ?_, ?_⟩
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ0] with v hv
      exact hL2 v hv
    · -- the points without a partner in the limit are not covered at any time
      have hcov : ∀ (s t : ℕ) (v : X), s ≤ t → (M s).1 v ≠ v → (M t).1 v ≠ v := by
        intro s t v hst hv
        induction t, hst using Nat.le_induction with
        | base => exact hv
        | succ t _ ih => exact hcov1 t v ih
      have h1 : ∀ i, ({v | L v = v} ∩ W) \ Z ⊆ {v | (M i).1 v = v} ∩ W := by
        rintro i v ⟨⟨h2, h2'⟩, h3⟩
        refine ⟨?_, h2'⟩
        by_contra h4
        obtain ⟨T, hT⟩ := hL2 v h3
        have h5 := hcov i (max i T) v (le_max_left _ _) h4
        rw [hT _ (le_max_right _ _)] at h5
        exact h5 h2
      have h2 : ∑' i, μ ({v | (M i).1 v = v} ∩ W) ≠ ∞ := by
        refine ne_top_of_le_ne_top hsum (tsum_le_tsum fun i => ?_)
        have h3 : (1 : ℝ≥0∞) ≤ r (i + 1) := by exact_mod_cast hr (i + 1) (by omega)
        calc μ ({v | (M i).1 v = v} ∩ W) = 1 * μ ({v | (M i).1 v = v} ∩ W) := (one_mul _).symm
          _ ≤ _ := by gcongr
      have h3 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top h2
      have h4 : μ (({v | L v = v} ∩ W) \ Z) = 0 :=
        nonpos_iff_eq_zero.1 (ge_of_tendsto' h3 fun i => measure_mono (h1 i))
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h4, measure_eq_zero_iff_ae_notMem.1 hZ0] with v h5 h6 h7 h8
      exact h5 ⟨⟨h8, h7⟩, h6⟩

omit [MeasurableEq X] in
/-- **Lemma 2 (a sequence of matchings).** The matching `M i` covers all points that `M (i - 1)` covers, and outside a null set `Z` it
has no augmenting path of length at most `2 r_i - 1`. The number `u_i` is the measure of `{v | M i v = v}`. -/
theorem lemma2 [StandardBorelSpace X] {h : ℕ → PartialEquiv X X} (hG : IsGivenBy G μ h) (hfin : ∀ x, (G.neighborSet x).Finite)
    (r : ℕ → ℕ) (hr : ∀ i, 1 ≤ i → 1 ≤ r i) :
    ∃ M : ℕ → X → X, (∀ i, IsMatching G (M i) ∧ Measurable (M i)) ∧ (∀ v, M 0 v = v) ∧
      (∀ i, 1 ≤ i → (∀ v, M (i - 1) v ≠ v → M i v ≠ v) ∧
        ∃ Z, μ Z = 0 ∧ ∀ p a, IsAugmenting G (M i) p a → a + 1 ≤ 2 * r i → ∃ j ≤ a, p j ∈ Z) ∧
      (∑' i, (r (i + 1) : ℝ≥0∞) * μ {v | M i v = v} ≠ ∞ → ∃ m : X → X, IsMatching G m ∧ Measurable m ∧
        (∀ᵐ v ∂μ, ∃ I, ∀ i ≥ I, M i v = m v) ∧ ∀ᵐ v ∂μ, m v ≠ v) := by
  obtain ⟨M, h1, h2, h3, h4⟩ := lemma2_on (hG.isGraph hfin) (W := univ) (fun _ _ _ => mem_univ _) r hr
  simp only [inter_univ, mem_univ, true_imp_iff] at h4
  refine ⟨M, h1, h2, fun i hi => ⟨(h3 i hi).1, ?_⟩, h4⟩
  obtain ⟨Z, hZ, h5⟩ := (h3 i hi).2
  exact ⟨Z, hZ, fun p a hp ha => ⟨0, Nat.zero_le a, h5 p a hp ha⟩⟩

end Paper10
