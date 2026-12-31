import RandomFinitePartitions.RandomBound
import Mathlib.Tactic.FieldSimp

/-! # §2.2. Coupling II, from the simultaneous-win formula to (1) -/

noncomputable section
open Set Filter Topology MeasureTheory OccasionalBounds
open scoped Classical
namespace RandomFinitePartitions

/-- The monotonicity and one-sided Lipschitz estimate for the sampling profile. -/
theorem phi_add {x y d : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) (c : 0 ≤ d) (h : x ≤ y + d) :
    phi x ≤ phi y + d := by
  have sub : phi x - phi y = (x-y) / ((1+x/2)*(1+y/2)) := by
    have px : 0 < 1+x/2 := by linarith
    have py : 0 < 1+y/2 := by linarith
    unfold phi
    field_simp
    ring
  have g : 1 ≤ (1+x/2)*(1+y/2) := by nlinarith [mul_nonneg a b]
  have e : phi x - phi y ≤ d := by
    rw [sub,div_le_iff₀ (by linarith)]
    nlinarith
  linarith

variable {ι Ω : Type} [MeasurableSpace Ω]

def denominator (F : Finset ι) (u v : ι → ℝ) (i : ι) :=
  ∑ j ∈ F, max (u j/u i) (v j/v i)

/-- A first-place tie at a label can only increase the lower bound below.
The simultaneous-win probability itself is supplied by (4). -/
theorem coefficient (F : Finset ι) (u v : ι → ℝ) (a : ∀ i ∈ F, 0 ≤ u i)
    (b : ∀ i ∈ F, 0 ≤ v i) {i : ι} (hi : i ∈ F) (ui : 0 < u i) (vi : 0 < v i) :
    min (u i) (v i) / (∑ j ∈ F, max (u j) (v j)) ≤ (denominator F u v i)⁻¹ := by
  have nonneg (j) (hj : j ∈ F) : 0 ≤ max (u j/u i) (v j/v i) :=
    le_max_of_le_left (div_nonneg (a j hj) ui.le)
  have d : 0 < denominator F u v i := by
    apply lt_of_lt_of_le _ (Finset.single_le_sum nonneg hi)
    exact lt_max_of_lt_left (div_pos ui ui)
  have t : 0 < ∑ j ∈ F, max (u j) (v j) := by
    exact lt_of_lt_of_le (lt_max_of_lt_left ui)
      (Finset.single_le_sum (f := fun k => max (u k) (v k))
        (fun k hk => le_max_of_le_left (a k hk)) hi)
  rw [← one_div,div_le_div_iff₀ t d,one_mul]
  unfold denominator
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [mul_max_of_nonneg _ _ (le_min ui.le vi.le)]
  apply max_le
  · apply le_trans _ (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (div_nonneg (a j hj) ui.le)).trans
      (mul_div_cancel₀ _ ui.ne').le
  · apply le_trans _ (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (div_nonneg (b j hj) vi.le)).trans
      (mul_div_cancel₀ _ vi.ne').le

theorem masses (F : Finset ι) (u v : ι → ℝ) (su : ∑ i ∈ F, u i = 1)
    (sv : ∑ i ∈ F, v i = 1) :
    (∑ i ∈ F, min (u i) (v i)) = 1 - (∑ i ∈ F, |u i - v i|)/2 ∧
    (∑ i ∈ F, max (u i) (v i)) = 1 + (∑ i ∈ F, |u i - v i|)/2 := by
  have p (i) : min (u i) (v i) = (u i + v i - |u i - v i|)/2 := by
    rcases le_total (u i) (v i) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
  have q (i) : max (u i) (v i) = (u i + v i + |u i - v i|)/2 := by
    rcases le_total (u i) (v i) with h|h
    · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
  simp_rw [p,q,← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_add_distrib,su,sv]
  constructor <;> ring

/-- Sum (4) over the disjoint common choices. -/
theorem agreement (F : Finset ι) (u v : ι → ℝ)
    (a : ∀ i ∈ F, 0 ≤ u i) (b : ∀ i ∈ F, 0 ≤ v i)
    (su : ∑ i ∈ F, u i = 1) (sv : ∑ i ∈ F, v i = 1)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f g : Ω → ι)
    (meas : ∀ i ∈ F, MeasurableSet {ω | f ω = i ∧ g ω = i})
    (formula : ∀ i ∈ F, 0 < u i → 0 < v i →
      μ.real {ω | f ω = i ∧ g ω = i} = (denominator F u v i)⁻¹) :
    μ.real {ω | f ω ≠ g ω} ≤ phi (∑ i ∈ F, |u i-v i|) := by
  let D := ∑ i ∈ F, |u i-v i|
  have nd : 0 ≤ D := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  let A (i : ι) := {ω | f ω = i ∧ g ω = i}
  have d : Set.PairwiseDisjoint (F : Set ι) A := fun i _ j _ ne =>
    Set.disjoint_left.mpr fun ω h k => ne (h.1.symm.trans k.1)
  have sub : {ω | f ω ≠ g ω} ⊆ (⋃ i ∈ F, A i)ᶜ := by
    intro ω ne both
    obtain ⟨i,_,q⟩ := mem_iUnion₂.mp both
    exact ne (q.1.trans q.2.symm)
  have win (i) (hi : i ∈ F) : min (u i) (v i) / (∑ j ∈ F, max (u j) (v j)) ≤
      μ.real (A i) := by
    by_cases hu : 0 < u i
    · by_cases hv : 0 < v i
      · exact (coefficient F u v a b hi hu hv).trans (formula i hi hu hv).symm.le
      · have e := le_antisymm (not_lt.mp hv) (b i hi)
        rw [e,min_eq_right hu.le,zero_div]
        exact measureReal_nonneg
    · have e := le_antisymm (not_lt.mp hu) (a i hi)
      rw [e,min_eq_left (b i hi),zero_div]
      exact measureReal_nonneg
  have m : MeasurableSet (⋃ i ∈ F, A i) := MeasurableSet.biUnion F.countable_toSet meas
  refine (measureReal_mono sub).trans ?_
  rw [measureReal_compl m,probReal_univ,measureReal_biUnion_finset d meas]
  refine (sub_le_sub_left (Finset.sum_le_sum win) 1).trans ?_
  obtain ⟨e,g⟩ := masses F u v su sv
  rw [← Finset.sum_div,e,g]
  change 1 - (1-D/2) / (1+D/2) ≤ phi D
  have p : 0 < 1+D/2 := by linarith
  unfold phi
  field_simp
  linarith

end RandomFinitePartitions
