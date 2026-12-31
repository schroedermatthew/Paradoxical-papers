import Paper10.Isolate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Paper 10: Lemma 6 (isolating families)

The tails at time `k` that pass the three tests represent different finite odd components of `G - Z`. The tails that fail one of the
tests are few. Condition (2) for the set `Z` gives (16).
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {G : SimpleGraph X} {m : X → X} {n l k s : ℕ} {φ : X → ℝ} {x x' y v w : X}

namespace Stage

variable {R : MPRel μ} (St : Stage R G m n l φ) [MeasurableEq X]
include St

theorem measurable_famRel : Measurable fun q : X × X => famRel G m n l φ k s q.1 q.2 := by
  have h : (fun q : X × X => famRel G m n l φ k s q.1 q.2) = fun q => ∃ x, R.r q.1 x ∧
      (q.1 ∈ Tail G m (clus G m n l φ l x) k ∧ q.2 ∈ Family G m (clus G m n l φ l x) (k + s) q.1) := by
    funext q
    exact propext ⟨fun ⟨x, h1, h2⟩ => ⟨x, R.equiv.symm (St.rel_clus (ev_subset h1.1)), h1, h2⟩, fun ⟨x, _, h⟩ => ⟨x, h⟩⟩
  rw [h]
  refine R.measurable_exists (Q := fun (q : X × X) x => q.1 ∈ Tail G m (clus G m n l φ l x) k ∧
    q.2 ∈ Family G m (clus G m n l φ l x) (k + s) q.1) measurable_fst (Measurable.and ?_ ?_)
  · exact (measurable_tail St.graph St.measurable (St.measurable_clus l)).comp
      (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
  · exact (measurable_family St.graph St.measurable (St.measurable_clus l)).comp
      ((measurable_snd.prodMk (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst))

theorem measurableSet_stay : MeasurableSet (stay G m n l φ k s) :=
  R.measurableSet_exists (F := fun x => {y | y ∈ Tail G m (clus G m n l φ l x) k ∧ y ∉ Od G m (clus G m n l φ l x) (k + s + 1)})
    ((measurable_tail St.graph St.measurable (St.measurable_clus l)).and
      (measurable_od St.graph St.measurable (St.measurable_clus l)).not) fun _ _ h => St.rel_clus (ev_subset h.1.1)

theorem measurableSet_late : MeasurableSet (lateDbl G m n l φ k s) := St.measurableSet_allB.diff St.measurableSet_allB

theorem measurableSet_deleted : MeasurableSet (deleted G m n l φ k s) :=
  ((St.measurableSet_head.union St.measurableSet_allH).union St.measurableSet_newSet).union St.measurableSet_late

/-- The members of the families of two tails that stay tails determine the tail. -/
theorem famRel_unique {y' : X} (hy : y ∈ stay G m n l φ k s) (hy' : y' ∈ stay G m n l φ k s) (h : famRel G m n l φ k s y v)
    (h' : famRel G m n l φ k s y' v) : y = y' := by
  obtain ⟨x, h1, h2⟩ := hy
  obtain ⟨x', h1', h2'⟩ := hy'
  rw [St.famRel_iff h1] at h
  rw [St.famRel_iff h1'] at h'
  have h3 : x = x' := St.clus_unique (isFamily_family.subset h) (isFamily_family.subset h')
  subst h3
  by_contra hne
  exact Set.disjoint_left.1 (family_disjoint St.matching (St.tail_later h1 h2) (St.tail_later h1' h2') hne h2 h2') h h'

/-- The tails that fail the first test have measure at most `μ(W_k)`. -/
theorem first_test : allT G m n l φ k \ stay G m n l φ k s ⊆ lateDbl G m n l φ k s := by
  rintro y ⟨⟨x, h1⟩, h2⟩
  have h3 : y ∈ Od G m (clus G m n l φ l x) (k + s + 1) := by_contra fun h => h2 ⟨x, h1, h⟩
  refine ⟨⟨x, ev_mono (by omega) h1.1, h3⟩, fun ⟨x', h4⟩ => ?_⟩
  obtain rfl := St.tail_unique h1 h4.1
  exact h1.2 h4.2

/-- The tails that fail the second test: each sends one unit to every member of its large family. -/
theorem second_test (hk : k + s ≤ l) :
    (s : ℝ≥0∞) * μ {y | y ∈ stay G m n l φ k s ∧ ¬(({v | famRel G m n l φ k s y v}.encard : ℝ≥0∞) ≤ s)} ≤ μ (allC G m n l φ (k + s)) := by
  have hsize := R.measurable_encard measurable_id (St.measurable_famRel (k := k) (s := s)) fun y v h => St.famRel_rel h
  have hm : MeasurableSet {y | y ∈ stay G m n l φ k s ∧ ¬(({v | famRel G m n l φ k s y v}.encard : ℝ≥0∞) ≤ s)} :=
    (St.measurableSet_stay.mem.and (measurableSet_setOfPred.1 (measurableSet_le hsize measurable_const)).not).setOf
  have h := R.mul_measure_le (St.measurable_famRel (k := k) (s := s)) (fun y v h => St.famRel_rel h) hm (St.measurableSet_allC (k := k + s)) (a := s) (b := 1)
    (fun y hy => ?_) (fun v hv => ?_)
  · rwa [one_mul] at h
  · obtain ⟨⟨x, h1, h2⟩, h3⟩ := hy
    have h4 : {v | famRel G m n l φ k s y v ∧ v ∈ allC G m n l φ (k + s)} = {v | famRel G m n l φ k s y v} := by
      ext v
      refine ⟨fun h => h.1, fun h => ⟨h, x, ?_⟩⟩
      have h5 := family_subset_dbl St.matching (St.tail_later h1 h2) ((St.famRel_iff h1).1 h)
      rw [St.clus_eq (St.mem_root (ev_subset h1.1)) hk]
      exact .inr h5
    rw [h4]
    exact (not_le.1 h3).le
  · have : {y | famRel G m n l φ k s y v ∧ y ∈ {y | y ∈ stay G m n l φ k s ∧
        ¬(({v | famRel G m n l φ k s y v}.encard : ℝ≥0∞) ≤ s)}}.encard ≤ 1 :=
      encard_le_one_iff.2 fun y y' h h' => St.famRel_unique h.2.1 h'.2.1 h.1 h'.1
    exact_mod_cast ENat.toENNReal_le.2 this

/-- The tails that fail the third test: each sends one unit to a point of `W_k` in its family. -/
theorem third_test : MeasurableSet {y | y ∈ stay G m n l φ k s ∧ ∃ v, famRel G m n l φ k s y v ∧ v ∈ lateDbl G m n l φ k s} ∧
    μ {y | y ∈ stay G m n l φ k s ∧ ∃ v, famRel G m n l φ k s y v ∧ v ∈ lateDbl G m n l φ k s} ≤ μ (lateDbl G m n l φ k s) := by
  have hm : MeasurableSet {y | y ∈ stay G m n l φ k s ∧ ∃ v, famRel G m n l φ k s y v ∧ v ∈ lateDbl G m n l φ k s} := by
    have h : {y | y ∈ stay G m n l φ k s ∧ ∃ v, famRel G m n l φ k s y v ∧ v ∈ lateDbl G m n l φ k s} =
        {y | y ∈ stay G m n l φ k s ∧ ∃ v, R.r y v ∧ (famRel G m n l φ k s y v ∧ v ∈ lateDbl G m n l φ k s)} := by
      ext y
      exact and_congr_right fun _ => ⟨fun ⟨v, h⟩ => ⟨v, St.famRel_rel h.1, h⟩, fun ⟨v, _, h⟩ => ⟨v, h⟩⟩
    rw [h]
    exact (St.measurableSet_stay.mem.and (R.measurable_exists (Q := fun y v => famRel G m n l φ k s y v ∧ v ∈ lateDbl G m n l φ k s)
      measurable_id (St.measurable_famRel.and (St.measurableSet_late.mem.comp measurable_snd)))).setOf
  refine ⟨hm, R.measure_le_of_injOn (St.measurable_famRel (k := k) (s := s)) (fun y v h => St.famRel_rel h) hm
    St.measurableSet_late ?_ ?_⟩
  · rintro y ⟨-, v, h1, h2⟩; exact ⟨v, h2, h1⟩
  · rintro v - y ⟨h1, -⟩ y' ⟨h2, -⟩ h h'; exact St.famRel_unique h1 h2 h h'

/-- The tails that pass all three tests represent different odd components of `G - Z`. -/
theorem retained (hk : k < l) :
    μ {y | y ∈ stay G m n l φ k s ∧ ({v | famRel G m n l φ k s y v}.encard : ℝ≥0∞) ≤ s ∧
      ¬∃ v, famRel G m n l φ k s y v ∧ v ∈ lateDbl G m n l φ k s} ≤ omega μ G (deleted G m n l φ k s) := by
  have hsize := R.measurable_encard measurable_id (St.measurable_famRel (k := k) (s := s)) fun y v h => St.famRel_rel h
  set N := {y | y ∈ stay G m n l φ k s ∧ ({v | famRel G m n l φ k s y v}.encard : ℝ≥0∞) ≤ s ∧
      ¬∃ v, famRel G m n l φ k s y v ∧ v ∈ lateDbl G m n l φ k s} with hN
  have hm : MeasurableSet N := by
    have h : N = {y | y ∈ stay G m n l φ k s ∧ ({v | famRel G m n l φ k s y v}.encard : ℝ≥0∞) ≤ s} \
        {y | y ∈ stay G m n l φ k s ∧ ∃ v, famRel G m n l φ k s y v ∧ v ∈ lateDbl G m n l φ k s} := by
      ext y
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, fun h => h3 h.2⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, fun h => h3 ⟨h1, h⟩⟩⟩
    rw [h]
    exact ((St.measurableSet_stay.mem.and (measurableSet_setOfPred.1 (measurableSet_le hsize measurable_const))).setOf).diff
      St.third_test.1
  -- the component of a retained tail
  have key : ∀ y ∈ N, ∃ x, y ∈ Tail G m (clus G m n l φ l x) k ∧ y ∉ deleted G m n l φ k s ∧
      comp G (deleted G m n l φ k s) y = insert y (Family G m (clus G m n l φ l x) (k + s) y) := by
    rintro y ⟨⟨x, h1, h2⟩, h3, h4⟩
    have h5 : {v | famRel G m n l φ k s y v} = Family G m (clus G m n l φ l x) (k + s) y := by
      ext v; exact St.famRel_iff h1
    refine ⟨x, h1, St.comp_eq hk h1 h2 ?_ ?_⟩
    · rw [h5] at h3; exact_mod_cast h3
    · exact Set.disjoint_left.2 fun v h6 h7 => h4 ⟨v, (St.famRel_iff h1).2 h6, h7⟩
  have hfam := isFam_oddComps St.graph (St.measurableSet_deleted (k := k) (s := s))
  have hsub : N ⊆ ⋃₀ oddComps G (deleted G m n l φ k s) := by
    intro y hy
    obtain ⟨x, -, h2, h3⟩ := key y hy
    rw [sUnion_oddComps, mem_ofPred_eq, h3]
    exact ⟨h2, St.odd_insert_family⟩
  have h := hfam.le_count hm fun K hK y hyK y' hyK' hy hy' => ?_
  · rwa [inter_eq_right.2 hsub] at h
  · obtain ⟨x, h1, h2, h3⟩ := key y hy
    obtain ⟨x', h1', -, -⟩ := key y' hy'
    rw [(mem_oddComps_iff hK hyK).2, h3] at hyK'
    rcases hyK' with h4 | h4
    · exact h4.symm
    · have h5 := isFamily_family.subset h4
      obtain rfl : x' = x := St.clus_unique (ev_subset h1'.1) h5
      obtain ⟨⟨x₁, h6, h7⟩, h8, h9⟩ := hy
      obtain rfl := St.tail_unique h1 h6.1
      have h10 : y' ∈ Dbl G m (clus G m n l φ l x') k := St.dbl_of_notMem_late (s := s)
        (dbl_mono (Nat.le_succ _) (family_subset_dbl St.matching (St.tail_later h1 h7) h4))
        fun h11 => h9 ⟨y', (St.famRel_iff h1).2 h4, h11⟩
      exact absurd h10.2 h1'.2

/-- **Lemma 6 (isolating families).** Let `0 ≤ k`, `s ≥ 1` and `t = k + s < l`, and let `W_k` be the set of the vertices that become
double in the inner searches between the times `k` and `t + 1`. Then (2) implies (16). -/
theorem lemma6 [IsFiniteMeasure μ] {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hT : StrictTutte μ G c) (hs : 1 ≤ s) (hk : k + s < l) :
    (1 - c) * μ.real (allT G m n l φ k) ≤
      2 * (μ.real (reached G m (n + (2 * l + 1)) \ reached G m n) + μ.real (Dbl G m univ (n + (2 * l + 1)) \ Dbl G m univ n)) +
      (μ.real (allC G m n l φ (k + 1)) - μ.real (allC G m n l φ k)) + 3 * μ.real (lateDbl G m n l φ k s) +
      μ.real (allC G m n l φ (k + s)) / s := by
  -- the measure of the deleted set
  have h1 := measureReal_union_le (μ := μ) (Head G m univ n ∪ allH G m n l φ k ∪ newSet G m n l φ k) (lateDbl G m n l φ k s)
  have h2 := measureReal_union_le (μ := μ) (Head G m univ n ∪ allH G m n l φ k) (newSet G m n l φ k)
  have h3 := measureReal_union_le (μ := μ) (Head G m univ n) (allH G m n l φ k)
  have h4 := St.newSet_le (k := k)
  have h5 := St.tail_le
  have h6 := St.allT_eq (k := k)
  have h7 := hT _ (St.measurableSet_deleted (k := k) (s := s))
  -- the four kinds of tails
  set N₁ := {y | y ∈ stay G m n l φ k s ∧ ({v | famRel G m n l φ k s y v}.encard : ℝ≥0∞) ≤ s ∧
      ¬∃ v, famRel G m n l φ k s y v ∧ v ∈ lateDbl G m n l φ k s} with hN₁
  set N₂ := {y | y ∈ stay G m n l φ k s ∧ ¬(({v | famRel G m n l φ k s y v}.encard : ℝ≥0∞) ≤ s)} with hN₂
  set N₃ := {y | y ∈ stay G m n l φ k s ∧ ∃ v, famRel G m n l φ k s y v ∧ v ∈ lateDbl G m n l φ k s} with hN₃
  have h8 : allT G m n l φ k ⊆ N₁ ∪ N₂ ∪ N₃ ∪ lateDbl G m n l φ k s := by
    intro y hy
    by_cases h9 : y ∈ stay G m n l φ k s
    · by_cases h10 : ({v | famRel G m n l φ k s y v}.encard : ℝ≥0∞) ≤ s
      · by_cases h11 : ∃ v, famRel G m n l φ k s y v ∧ v ∈ lateDbl G m n l φ k s
        · exact .inl (.inr ⟨h9, h11⟩)
        · exact .inl (.inl (.inl ⟨h9, h10, h11⟩))
      · exact .inl (.inl (.inr ⟨h9, h10⟩))
    · exact .inr (St.first_test ⟨hy, h9⟩)
  have h9 : μ.real (allT G m n l φ k) ≤ μ.real N₁ + μ.real N₂ + μ.real N₃ + μ.real (lateDbl G m n l φ k s) :=
    (measureReal_mono h8).trans ((measureReal_union_le _ _).trans (add_le_add_left ((measureReal_union_le _ _).trans
      (add_le_add_left (measureReal_union_le _ _) _)) _))
  have h10 : μ.real N₁ ≤ (omega μ G (deleted G m n l φ k s)).toReal :=
    ENNReal.toReal_mono (omega_ne_top St.graph St.measurableSet_deleted) (St.retained (by omega))
  have h11 : (s : ℝ) * μ.real N₂ ≤ μ.real (allC G m n l φ (k + s)) := by
    have := ENNReal.toReal_mono (by finiteness) (St.second_test (k := k) (s := s) hk.le)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
  have h12 : μ.real N₃ ≤ μ.real (lateDbl G m n l φ k s) := ENNReal.toReal_mono (by finiteness) St.third_test.2
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have h13 : μ.real N₂ ≤ μ.real (allC G m n l φ (k + s)) / s := by rw [le_div_iff₀ hs']; linarith
  have h14 : 0 ≤ μ.real (lateDbl G m n l φ k s) := measureReal_nonneg
  have h15 : (0 : ℝ) ≤ μ.real (reached G m (n + (2 * l + 1)) \ reached G m n) := measureReal_nonneg
  have h16 : (0 : ℝ) ≤ μ.real (Dbl G m univ (n + (2 * l + 1)) \ Dbl G m univ n) := measureReal_nonneg
  have h17 : 0 ≤ μ.real (allC G m n l φ (k + 1)) - μ.real (allC G m n l φ k) :=
    sub_nonneg.2 (measureReal_mono fun v ⟨x, h⟩ => ⟨x, St.clus_mono (Nat.le_succ k) h⟩)
  have h18 : c * μ.real (deleted G m n l φ k s) ≤ c * μ.real (allT G m n l φ k) +
      (2 * (μ.real (reached G m (n + (2 * l + 1)) \ reached G m n) + μ.real (Dbl G m univ (n + (2 * l + 1)) \ Dbl G m univ n)) +
      (μ.real (allC G m n l φ (k + 1)) - μ.real (allC G m n l φ k)) + μ.real (lateDbl G m n l φ k s)) := by
    set Q := 2 * (μ.real (reached G m (n + (2 * l + 1)) \ reached G m n) + μ.real (Dbl G m univ (n + (2 * l + 1)) \ Dbl G m univ n)) +
      (μ.real (allC G m n l φ (k + 1)) - μ.real (allC G m n l φ k)) + μ.real (lateDbl G m n l φ k s) with hQ
    have hQ0 : 0 ≤ Q := by rw [hQ]; linarith
    have hle : μ.real (deleted G m n l φ k s) ≤ μ.real (allT G m n l φ k) + Q := by
      rw [hQ]; unfold deleted; linarith [h5.1, h5.2]
    calc c * μ.real (deleted G m n l φ k s) ≤ c * (μ.real (allT G m n l φ k) + Q) := mul_le_mul_of_nonneg_left hle hc0
      _ = c * μ.real (allT G m n l φ k) + c * Q := by ring
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hc1 hQ0]
  linarith

end Stage

end Paper10
