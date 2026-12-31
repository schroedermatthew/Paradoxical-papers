import InvariantSampling.ChoicesFinite
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Almost-everywhere finite partitions for a countable amenable group.
The finite list from the invariant-sampling construction works pointwise.
Averaging over the given law selects one entry for each finite test. -/

open MeasureTheory Filter Finset InvariantSampling.Choices
open scoped ENNReal
noncomputable section
namespace LampSpeed

private lemma low_failure {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {d : ℕ} (hd : 0 < d) (bad : X → Finset (Fin d))
    (hb : ∀ i, Measurable fun x => i ∈ bad x)
    (ε : ℝ) (bound : ∀ x, ((bad x).card : ℝ) < ε * d) :
    ∃ i, μ {x | i ∈ bad x} ≤ ENNReal.ofReal ε := by
  classical
  let A (i : Fin d) : Set X := {x | i ∈ bad x}
  have hm (i) : MeasurableSet (A i) := (hb i).setOf
  let f (i : Fin d) := (A i).indicator (fun _ : X => (1 : ℝ))
  have hi (i) : Integrable (f i) μ := (integrable_const _).indicator (hm i)
  have hsum (x) : ∑ i, f i x ≤ ε * d := by
    calc
      _ = ∑ i ∈ bad x, f i x := (sum_subset (subset_univ _) fun i _ hi =>
        Set.indicator_of_notMem (show x ∉ A i from hi) _).symm
      _ = ∑ _ ∈ bad x, (1 : ℝ) := sum_congr rfl fun i hi =>
        Set.indicator_of_mem (show x ∈ A i from hi) _
      _ ≤ _ := by simpa using (bound x).le
  have h : (∑ i, μ.real (A i)) ≤ ε * d := by
    calc
      _ = ∑ i, ∫ x, f i x ∂μ :=
        sum_congr rfl fun i _ => (integral_indicator_one (hm i)).symm
      _ = ∫ x, ∑ i, f i x ∂μ := (integral_finsetSum _ fun i _ => hi i).symm
      _ ≤ ∫ _ : X, ε * d ∂μ :=
        integral_mono (integrable_finsetSum _ fun i _ => hi i) (integrable_const _) hsum
      _ = _ := by simp
  have he : ∃ i, μ.real (A i) ≤ ε := by
    by_contra! h'
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have ht : (∑ _ : Fin d, ε) < ∑ i, μ.real (A i) :=
      sum_lt_sum_of_nonempty univ_nonempty (fun i _ => h' i)
    apply (ht.trans_le h).ne
    simp [mul_comm]
  obtain ⟨i, hi'⟩ := he
  exact ⟨i, (ofReal_measureReal (measure_ne_top μ (A i))).symm.le.trans
    (ENNReal.ofReal_le_ofReal hi')⟩

variable {G X : Type} [Group G] [Countable G] [MeasurableSpace X] [StandardBorelSpace X]
  [MulAction G X] [MeasurableConstSMul G X]

/-- There is a sequence of Borel partitions with finite cells contained in
orbits. Almost surely every translate of the base point lies in the same
cell as that point at all sufficiently large stages. -/
theorem ae_partitions (amen : RightFolner G) (μ : Measure X) [IsProbabilityMeasure μ] :
    ∃ P : ℕ → X → X, (∀ n, Measurable (P n)) ∧
      (∀ n x, {y | P n x = P n y}.Finite) ∧
      (∀ n x y, P n x = P n y → ∃ g : G, g • x = y) ∧
      ∀ᵐ x ∂μ, ∀ g : G, ∀ᶠ n in atTop, P n x = P n (g • x) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat G
  let T (n : ℕ) := insert 1 ((range n).image e)
  have exhaust (g : G) : ∀ᶠ n in atTop, g ∈ T n := by
    obtain ⟨i, rfl⟩ := he g
    exact (eventually_gt_atTop i).mono fun n hn =>
      mem_insert_of_mem (mem_image.mpr ⟨i, mem_range.mpr hn, rfl⟩)
  let ε (n : ℕ) := (1/2 : ℝ)^(n+1)
  choose p hp using fun n => finite_partitions_real (X := X) amen (T n)
    (mem_insert_self _ _) (ε n) (by unfold ε; positivity)
  choose i hi using fun n => low_failure μ (p n).pos (fun x => (p n).bad (T n) x)
    ((p n).borel_bad (T n)) (ε n) (hp n)
  refine ⟨fun n => (p n).name (i n), fun n => (p n).borel (i n), ?_, ?_, ?_⟩
  · intro n x
    apply ((p n).moves.finite_toSet.image (fun g => g • x)).subset
    intro y hy
    exact (p n).bound (i n) x y hy
  · intro n x y h
    obtain ⟨g, _, hg⟩ := (p n).bound (i n) x y h
    exact ⟨g, hg⟩
  · let B (n : ℕ) := {x | i n ∈ (p n).bad (T n) x}
    have hs : Summable ε := by
      simpa only [ε, pow_succ] using summable_geometric_two.mul_right ((1:ℝ)/2)
    have ht : (∑' n, μ (B n)) ≠ ∞ :=
      ((tsum_le_tsum (f := fun n => μ (B n))
        (g := fun n => ENNReal.ofReal (ε n)) hi).trans_lt hs.tsum_ofReal_lt_top).ne
    filter_upwards [ae_eventually_notMem ht] with x hx
    intro g
    filter_upwards [exhaust g, hx] with n hn hnx
    by_contra h
    apply hnx
    change i n ∈ (p n).bad (T n) x
    unfold Family.bad
    exact mem_filter.mpr ⟨mem_univ _, g, hn, h⟩

end LampSpeed
