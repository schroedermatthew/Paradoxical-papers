import Paper10.LemmaTwo
import Paper10.StageMeasure
import Paper10.TwoSides
import Mathlib.MeasureTheory.Measure.Real

/-!
# Paper 10: graphs with two sides (Lemma 9)

`H` is a locally finite Borel graph in which every edge joins a point of `P` to a point of `Q`. The set `D_k` of the paper consists of
the points of `P` that an even alternating path of length at most `2k` reaches from an uncovered point. This is `grow H M P k`.
-/

namespace Paper10

open MeasureTheory Set Function Filter
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} {H : SimpleGraph X} {P Q J : Set X} {M : X → X} {i k : ℕ}

/-- The set `N(J)` of all neighbors of points of `J`. -/
def nbrs (H : SimpleGraph X) (J : Set X) : Set X := {y | ∃ x ∈ J, H.Adj x y}

/-- Every edge of `H` joins a point of `P` to a point of `Q`. -/
def TwoSided (H : SimpleGraph X) (P Q : Set X) : Prop := ∀ x y, H.Adj x y → (x ∈ P ∧ y ∈ Q) ∨ (x ∈ Q ∧ y ∈ P)

/-- The set `D_k` in the proof of Lemma 9. -/
def grow (H : SimpleGraph X) (M : X → X) (P : Set X) (k : ℕ) : Set X := Ev H M univ k ∩ P

theorem TwoSided.of_left (h : TwoSided H P Q) (hPQ : Disjoint P Q) {x y : X} (hx : x ∈ P) (e : H.Adj x y) : y ∈ Q :=
  (h x y e).elim (fun h => h.2) fun h' => absurd h'.1 (Set.disjoint_left.1 hPQ hx)

theorem TwoSided.of_right (h : TwoSided H P Q) (hPQ : Disjoint P Q) {x y : X} (hx : x ∈ Q) (e : H.Adj x y) : y ∈ P :=
  (h x y e).elim (fun h' => absurd hx (Set.disjoint_left.1 hPQ h'.1)) fun h => h.2

/-- The sides of the points of a path that ends in `P` at an even place. -/
theorem TwoSided.path (h : TwoSided H P Q) (hPQ : Disjoint P Q) {p : ℕ → X} {a s : ℕ} (hp : Alt H M univ s p a) (ha : Even a)
    (hP : p a ∈ P) : ∀ j ≤ a, (Even j → p j ∈ P) ∧ (Odd j → p j ∈ Q) := by
  -- count the places from the end
  have h1 : ∀ n ≤ a, (Even n → p (a - n) ∈ P) ∧ (Odd n → p (a - n) ∈ Q) := by
    intro n hn
    induction n with
    | zero => exact ⟨fun _ => hP, fun h => absurd h (by decide)⟩
    | succ n ih =>
      have h2 := hp.adj (a - (n + 1)) (by omega)
      rw [show a - (n + 1) + 1 = a - n by omega] at h2
      obtain ⟨h3, h4⟩ := ih (by omega)
      constructor
      · intro h5
        exact h.of_right hPQ (h4 (by rw [Nat.even_iff] at h5; rw [Nat.odd_iff]; omega)) h2.symm
      · intro h5
        exact h.of_left hPQ (h3 (by rw [Nat.odd_iff] at h5; rw [Nat.even_iff]; omega)) h2.symm
  intro j hj
  have h2 := h1 (a - j) (by omega)
  rw [show a - (a - j) = j by omega] at h2
  rw [Nat.even_iff] at ha
  exact ⟨fun h3 => h2.1 (by rw [Nat.even_iff] at h3 ⊢; omega), fun h3 => h2.2 (by rw [Nat.odd_iff] at h3 ⊢; omega)⟩

/-- A neighbor of `D_k` is reached by an odd path of length at most `2k + 1` from an uncovered point. -/
theorem nbrs_grow_subset (h : TwoSided H P Q) (hPQ : Disjoint P Q) (hM : IsMatching H M) :
    nbrs H (grow H M P k) ⊆ Od H M univ (k + 1) := by
  rintro v ⟨w, ⟨⟨a, ha, hak, u, hu, p, hp, rfl, rfl⟩, hwP⟩, hwv⟩
  have hvQ : v ∈ Q := h.of_left hPQ hwP hwv
  by_cases hon : ∃ j ≤ a, p j = v
  · obtain ⟨j, hj, rfl⟩ := hon
    have hodd : Odd j := by
      by_contra h1
      exact Set.disjoint_left.1 hPQ ((h.path hPQ hp ha hwP j hj).1 (Nat.not_odd_iff_even.1 h1)) hvQ
    refine ⟨j, hodd, ?_, p 0, hu, p, hp.take hj, rfl, rfl⟩
    omega
  · push Not at hon
    exact mem_od_of_path hM hu hp ha hak hwv hon

theorem nbrs_subset (h : TwoSided H P Q) (hPQ : Disjoint P Q) (hJ : J ⊆ P) : nbrs H J ⊆ Q := fun _ ⟨_, hx, e⟩ => h.of_left hPQ (hJ hx) e

section Measure

variable [MeasurableEq X]

theorem measurableSet_nbrs (hH : R.IsGraph H) (hJ : MeasurableSet J) : MeasurableSet (nbrs H J) :=
  R.measurableSet_exists (F := fun x => {y | x ∈ J ∧ H.Adj x y}) ((hJ.mem.comp measurable_fst).and hH.measurable) fun _ _ h => hH.rel h.2

theorem measurableSet_grow (hH : R.IsGraph H) (hMm : Measurable M) (hP : MeasurableSet P) : MeasurableSet (grow H M P k) :=
  (measurableSet_ev hH hMm MeasurableSet.univ).inter hP

variable [IsFiniteMeasure μ]

/-- Formula (23). -/
theorem formula23 (hH : R.IsGraph H) (h : TwoSided H P Q) (hPQ : Disjoint P Q) (hP : MeasurableSet P) (hM : IsMatching H M)
    (hMm : Measurable M) {Z : Set X} (hZ : μ Z = 0) (hno : ∀ p a, IsAugmenting H M p a → a + 1 ≤ 2 * i → p 0 ∈ Z) (hk : k < i) :
    μ.real (grow H M P 0) + μ.real (nbrs H (grow H M P k)) ≤ μ.real (grow H M P (k + 1)) := by
  set N := nbrs H (grow H M P k) with hN
  have hNm : MeasurableSet N := measurableSet_nbrs hH (measurableSet_grow hH hMm hP)
  -- almost all neighbors are covered
  set N' := N ∩ {v | M v ≠ v} with hN'
  have hcovm : MeasurableSet {v | M v ≠ v} := (hMm.eq measurable_id).not.setOf
  have hN'm : MeasurableSet N' := hNm.inter hcovm
  have h1 : μ.real N = μ.real N' := by
    refine measureReal_congr ?_
    filter_upwards [R.ae_class (measure_eq_zero_iff_ae_notMem.1 hZ)] with v hv
    refine ⟨fun hvN => ⟨hvN, fun hfix => ?_⟩, fun h => h.1⟩
    obtain ⟨a, ha, hak, u, hu, p, hp, h2, h3⟩ := nbrs_grow_subset h hPQ hM hvN
    rw [free_univ] at hu
    refine hv u (R.symm (h2 ▸ h3 ▸ hp.rel hH le_rfl)) ?_
    rw [← h2]
    exact hno p a ⟨hp, ha, by rw [h2]; exact hu, by rw [h3]; exact hfix⟩ (by omega)
  -- the partners of these neighbors
  have h2 : M '' N' ⊆ grow H M P (k + 1) \ grow H M P 0 := by
    rintro _ ⟨v, ⟨hvN, hv⟩, rfl⟩
    have hvQ : v ∈ Q := nbrs_subset h hPQ inter_subset_right hvN
    refine ⟨⟨(partner_mem_ev_iff hM (mem_univ v) ?_).2 (nbrs_grow_subset h hPQ hM hvN), h.of_right hPQ hvQ (hM.adj v hv)⟩, ?_⟩
    · rw [free_univ]; exact hv
    · rintro ⟨h3, -⟩
      rw [ev_zero, free_univ] at h3
      have h4 : M (M v) = M v := h3
      rw [hM.invol] at h4
      exact hv h4.symm
  have h3 : MeasurableSet (M '' N') := by
    have : M '' N' = M ⁻¹' N' := by
      ext v
      exact ⟨fun ⟨w, hw, e⟩ => by rw [mem_preimage, ← e, hM.invol]; exact hw, fun hv => ⟨M v, hv, hM.invol v⟩⟩
    rw [this]; exact hMm hN'm
  have h4 : μ.real (M '' N') = μ.real N' := by
    rw [measureReal_def, measureReal_def, R.measure_image hMm (hM.rel hH) hN'm h3 hM.injective.injOn rfl]
  have h5 : grow H M P 0 ⊆ grow H M P (k + 1) := inter_subset_inter_left _ (ev_mono (Nat.zero_le _))
  have h6 := measureReal_sdiff (μ := μ) h5 (measurableSet_grow hH hMm hP)
  have h7 := measureReal_mono (μ := μ) h2
  rw [h1]
  linarith

theorem grow_zero : grow H M P 0 = {v | M v = v} ∩ P := by rw [grow, ev_zero, free_univ]

/-- A matching covers the same measure on both sides. -/
theorem uncovered_add (hH : R.IsGraph H) (h : TwoSided H P Q) (hPQ : Disjoint P Q) (hP : MeasurableSet P) (hQ : MeasurableSet Q)
    (hM : IsMatching H M) (hMm : Measurable M) :
    μ.real ({x | M x = x} ∩ Q) + μ.real P = μ.real ({x | M x = x} ∩ P) + μ.real Q := by
  have hU : MeasurableSet {x | M x = x} := (hMm.eq measurable_id).setOf
  have h1 : M '' (P \ {x | M x = x}) = Q \ {x | M x = x} := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      exact ⟨h.of_left hPQ hx (hM.adj x hx'), fun h2 : M (M x) = M x => hx' (by rw [hM.invol] at h2; exact h2.symm)⟩
    · rintro ⟨hy, hy'⟩
      exact ⟨M y, ⟨h.of_right hPQ hy (hM.adj y hy'), fun h2 : M (M y) = M y => hy' (by rw [hM.invol] at h2; exact h2.symm)⟩, hM.invol y⟩
  have h2 : μ.real (P \ {x | M x = x}) = μ.real (Q \ {x | M x = x}) := by
    rw [measureReal_def, measureReal_def, R.measure_image hMm (hM.rel hH) (hP.diff hU) (hQ.diff hU) hM.injective.injOn h1]
  have h3 := measureReal_inter_add_sdiff (μ := μ) (s := P) hU
  have h4 := measureReal_inter_add_sdiff (μ := μ) (s := Q) hU
  rw [inter_comm _ Q, inter_comm _ P]
  linarith

variable [StandardBorelSpace X]

/-- **Lemma 9(a)** for a graph inside the relation `R`. -/
theorem lemma9_a_on (hH : R.IsGraph H) (h : TwoSided H P Q) (hPQ : Disjoint P Q) (hP : MeasurableSet P)
    (hJ : ∀ J ⊆ P, MeasurableSet J → μ.real J ≤ μ.real (nbrs H J)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : X → X, IsMatching H m ∧ Measurable m ∧ μ.real ({x | m x = x} ∩ P) ≤ ε := by
  obtain ⟨M, hM1, -, hM2, -⟩ := lemma2_on hH (W := univ) (fun _ _ _ => mem_univ _) (fun i => i) fun i hi => hi
  obtain ⟨i, hi⟩ := exists_nat_gt (μ.real P / ε)
  have hi1 : 1 ≤ i + 1 := by omega
  obtain ⟨Z, hZ, hno⟩ := (hM2 (i + 1) hi1).2
  refine ⟨M (i + 1), (hM1 _).1, (hM1 _).2, ?_⟩
  rw [← grow_zero (H := H)]
  have h1 := linear_growth (i := i + 1) (x := fun k => μ.real (grow H (M (i + 1)) P k))
    (ν := fun k => μ.real (nbrs H (grow H (M (i + 1)) P k))) (p := μ.real P)
    (fun k hk => formula23 hH h hPQ hP (hM1 _).1 (hM1 _).2 hZ hno hk)
    (fun k _ => hJ _ inter_subset_right (measurableSet_grow hH (hM1 _).2 hP)) (measureReal_mono inter_subset_right)
  refine h1.trans ?_
  have h2 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) + 1 := by positivity
  rw [div_le_iff₀ h2]
  rw [div_lt_iff₀ hε] at hi
  push_cast
  nlinarith

/-- **Lemma 9(b)** for a graph inside the relation `R`. -/
theorem lemma9_b_on (hH : R.IsGraph H) (h : TwoSided H P Q) (hPQ : Disjoint P Q) (hP : MeasurableSet P) (hQ : MeasurableSet Q)
    {a η : ℝ} (ha : 0 < a) (hPa : μ.real P = a) (hQa : μ.real Q = a) (hη : 0 < η)
    (hJ : ∀ J ⊆ P, MeasurableSet J → μ.real J + η * (μ.real J * (a - μ.real J)) ≤ μ.real (nbrs H J)) :
    ∃ m : X → X, IsMatching H m ∧ Measurable m ∧ ∀ᵐ x ∂μ, x ∈ P ∪ Q → m x ≠ x := by
  -- we may decrease `η`
  obtain ⟨η', hη0, hη1, hη2⟩ : ∃ η', 0 < η' ∧ η' ≤ η ∧ η' * a / 2 < 1 := by
    refine ⟨min η (1 / a), by positivity, min_le_left _ _, ?_⟩
    have h1 : min η (1 / a) * a ≤ 1 / a * a := by gcongr; exact min_le_right _ _
    rw [one_div_mul_cancel ha.ne'] at h1
    linarith
  set q := (1 + η' * a / 2)⁻¹ with hq
  have hθ0 : 0 < η' * a / 2 := by positivity
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  obtain ⟨M, hM1, -, hM2, hM3⟩ := lemma2_on hH (W := P ∪ Q) (fun x y e => (h x y e).elim (fun h => .inl h.1) fun h => .inr h.1)
    (fun i => i) fun i hi => hi
  -- the uncovered part of `P` at the stage `i`
  have hdecay : ∀ i, μ.real ({x | M i x = x} ∩ P) ≤ a * q ^ ((i - 1) / 2) := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simpa using (measureReal_mono (μ := μ) inter_subset_right).trans hPa.le
    obtain ⟨Z, hZ, hno⟩ := (hM2 i hi).2
    rw [← grow_zero (H := H)]
    refine two_sided_decay hi ha hη0 hη2 (x := fun k => μ.real (grow H (M i) P k)) (ν := fun k => μ.real (nbrs H (grow H (M i) P k)))
      (fun k => measureReal_nonneg) (fun k => hPa ▸ measureReal_mono inter_subset_right)
      (fun k hk => formula23 hH h hPQ hP (hM1 _).1 (hM1 _).2 hZ hno hk) (fun k _ => ?_)
    refine le_trans ?_ (hJ (grow H (M i) P k) inter_subset_right (measurableSet_grow hH (hM1 _).2 hP))
    have h1 : 0 ≤ a - μ.real (grow H (M i) P k) := sub_nonneg.2 (hPa ▸ measureReal_mono inter_subset_right)
    gcongr
  obtain ⟨m, hm, hmm, -, hcov⟩ := hM3 (by
    have h1 : Summable fun i : ℕ => 2 * a * (((i : ℝ) + 1) * q ^ ((i - 1) / 2)) := (summable_decay hq0 hq1).mul_left _
    refine ne_top_of_le_ne_top h1.tsum_ofReal_ne_top (tsum_le_tsum fun i => ?_)
    have hU : MeasurableSet {x | M i x = x} := ((hM1 i).2.eq measurable_id).setOf
    have h2 : μ.real ({x | M i x = x} ∩ (P ∪ Q)) ≤ 2 * (a * q ^ ((i - 1) / 2)) := by
      rw [inter_union_distrib_left]
      refine (measureReal_union_le _ _).trans ?_
      linarith [hdecay i, uncovered_add hH h hPQ hP hQ (hM1 i).1 (hM1 i).2]
    rw [show 2 * a * (((i : ℝ) + 1) * q ^ ((i - 1) / 2)) = ((i + 1 : ℕ) : ℝ) * (2 * (a * q ^ ((i - 1) / 2))) by push_cast; ring,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    gcongr
    exact (ENNReal.le_ofReal_iff_toReal_le (by finiteness) (measureReal_nonneg.trans h2)).2 h2)
  exact ⟨m, hm, hmm, hcov⟩

end Measure

variable [StandardBorelSpace X] [IsFiniteMeasure μ] {h : ℕ → PartialEquiv X X}

/-- **Lemma 9(a) (two sides).** The set `{x | m x = x} ∩ P` consists of the points of `P` that the matching does not cover. -/
theorem lemma9_a (hH : IsGivenBy H μ h) (hfin : ∀ x, (H.neighborSet x).Finite) (hs : TwoSided H P Q) (hPQ : Disjoint P Q)
    (hP : MeasurableSet P) (hJ : ∀ J ⊆ P, MeasurableSet J → μ.real J ≤ μ.real (nbrs H J)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : X → X, IsMatching H m ∧ Measurable m ∧ μ.real ({x | m x = x} ∩ P) ≤ ε :=
  lemma9_a_on (hH.isGraph hfin) hs hPQ hP hJ hε

/-- **Lemma 9(b) (two sides).** The hypothesis `hJ` is (22). -/
theorem lemma9_b (hH : IsGivenBy H μ h) (hfin : ∀ x, (H.neighborSet x).Finite) (hs : TwoSided H P Q) (hPQ : Disjoint P Q)
    (hP : MeasurableSet P) (hQ : MeasurableSet Q) {a η : ℝ} (ha : 0 < a) (hPa : μ.real P = a) (hQa : μ.real Q = a) (hη : 0 < η)
    (hJ : ∀ J ⊆ P, MeasurableSet J → μ.real J + η * (μ.real J * (a - μ.real J)) ≤ μ.real (nbrs H J)) :
    ∃ m : X → X, IsMatching H m ∧ Measurable m ∧ ∀ᵐ x ∂μ, x ∈ P ∪ Q → m x ≠ x :=
  lemma9_b_on (hH.isGraph hfin) hs hPQ hP hQ ha hPa hQa hη hJ

end Paper10
