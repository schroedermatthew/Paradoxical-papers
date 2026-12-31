import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.Linarith

/-! Sections 4–5. Twice the one-sided total variation of two probability
measures. A countable algebra suffices to compute it, hence it is Borel. -/

open MeasureTheory MeasurableSpace Set
open scoped ENNReal symmDiff
noncomputable section
namespace InvariantSampling

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

def variation (p q : Measure X) : ℝ :=
  ⨆ s : {s : Set X // MeasurableSet s}, 2 * (p.real s - q.real s)

private lemma bound (p q : Measure X) [IsProbabilityMeasure p] (s : Set X) :
    2 * (p.real s - q.real s) ≤ 2 := by
  linarith [show p.real s ≤ 1 from measureReal_le_one, show 0 ≤ q.real s from measureReal_nonneg]

lemma test_le (p q : Measure X) [IsProbabilityMeasure p] {s : Set X} (hs : MeasurableSet s) :
    2 * (p.real s - q.real s) ≤ variation p q :=
  le_ciSup (f := fun t : {s : Set X // MeasurableSet s} => 2 * (p.real t - q.real t))
    ⟨2, forall_mem_range.mpr fun t => bound p q t⟩ ⟨s, hs⟩

lemma variation_le {p q : Measure X} {c : ℝ}
    (h : ∀ s, MeasurableSet s → 2 * (p.real s - q.real s) ≤ c) :
    variation p q ≤ c := by
  let : Nonempty {s : Set X // MeasurableSet s} := ⟨∅, MeasurableSet.empty⟩
  exact ciSup_le fun s => h s s.property

lemma variation_range (p q : Measure X) [IsProbabilityMeasure p] :
    variation p q ∈ Icc (0 : ℝ) 2 :=
  ⟨by simpa using test_le p q MeasurableSet.empty, variation_le fun s _ => bound p q s⟩

private lemma algebra [CountablyGenerated X] :
    ∃ C : Set (Set X), C.Countable ∧ IsSetAlgebra C ∧
      ‹MeasurableSpace X› = generateFrom C := by
  refine ⟨generateSetAlgebra (countableGeneratingSet X),
    countable_generateSetAlgebra countable_countableGeneratingSet,
    isSetAlgebra_generateSetAlgebra, le_antisymm ?_ (generateFrom_le ?_)⟩
  · exact generateFrom_countableGeneratingSet.ge.trans (generateFrom_mono self_subset_generateSetAlgebra)
  · intro s hs
    induction hs using generateSetAlgebra_induction with
    | base t ht => exact measurableSet_countableGeneratingSet ht
    | empty => exact MeasurableSet.empty
    | compl _ _ ih => exact ih.compl
    | union _ _ _ _ ih ik => exact ih.union ik

private lemma real_sub_le (p : Measure X) [IsFiniteMeasure p]
    {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    p.real s - p.real t ≤ p.real (s ∆ t) := by
  have h := MeasuredSets.real_sub_real_le_dist (μ := p) ⟨s, hs⟩ ⟨t, ht⟩
  exact h.trans_eq (MeasuredSets.dist_def (μ := p) ⟨s, hs⟩ ⟨t, ht⟩)

private lemma on_algebra (p q : Measure X) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {C : Set (Set X)} (ha : IsSetAlgebra C) (hg : ‹MeasurableSpace X› = generateFrom C) :
    variation p q = ⨆ t : C, 2 * (p.real t - q.real t) := by
  let : Nonempty C := ⟨univ, ha.univ_mem⟩
  have hm {t : Set X} (ht : t ∈ C) : MeasurableSet t := by
    exact hg.ge _ (measurableSet_generateFrom ht)
  refine le_antisymm (variation_le fun s hs => ?_) (ciSup_le fun t => test_le p q (hm t.property))
  by_contra! H
  let r := ⨆ t : C, 2 * (p.real t - q.real t)
  let ε := p.real s - q.real s - r / 2
  have hε : 0 < ε := by unfold ε r; linarith
  obtain ⟨t, ht, h⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := p + q) ha.isSetRing
    ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr ha.univ_mem, by simp⟩ hg hs
    (ENNReal.ofReal_pos.mpr hε)
  have h₁ : (p + q).real (t ∆ s) < ε := ENNReal.lt_ofReal_iff_toReal_lt
    (measure_ne_top _ _) |>.mp h
  rw [measureReal_add_apply] at h₁
  have h₂ : 2 * (p.real t - q.real t) ≤ r :=
    le_ciSup (f := fun u : C => 2 * (p.real u - q.real u))
      ⟨2, forall_mem_range.mpr fun u => bound p q u⟩ ⟨t, ht⟩
  have h₃ := real_sub_le p hs (hm ht)
  rw [symmDiff_comm] at h₃
  unfold ε at h₁
  linarith [real_sub_le q (hm ht) hs]

theorem measurable_variation {p q : Y → Measure X} [CountablyGenerated X]
    [∀ y, IsProbabilityMeasure (p y)] [∀ y, IsProbabilityMeasure (q y)]
    (hp : Measurable p) (hq : Measurable q) :
    Measurable fun y => variation (p y) (q y) := by
  obtain ⟨C, hc, ha, hg⟩ := algebra (X := X)
  let : Countable C := hc.to_subtype
  simp_rw [on_algebra _ _ ha hg]
  refine Measurable.iSup fun t => ?_
  have ht : MeasurableSet (t : Set X) :=
    hg.ge _ (measurableSet_generateFrom t.property)
  exact measurable_const.mul (((Measure.measurable_coe ht).comp hp).ennreal_toReal.sub
    ((Measure.measurable_coe ht).comp hq).ennreal_toReal)

end InvariantSampling
