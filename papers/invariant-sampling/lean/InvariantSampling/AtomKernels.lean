import InvariantSampling.Atoms
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Theorem C, §4. Borel entries and measurable probability rows

For a family of probability measures concentrated on enumerated classes,
measurability as a kernel is equivalent to joint measurability of individual
masses on the relation. In the reverse direction only first occurrences
in the class enumeration contribute to a sum.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace InvariantSampling

variable {X : Type} [MeasurableSpace X] [MeasurableEq X] {E : Setoid X}

/-- Joint measurability of the singleton mass, by evaluating a measurable
kernel on sections of the equality set. -/
theorem measurable_atom_joint {p : X → Measure X} [∀ x, IsProbabilityMeasure (p x)]
    (hp : Measurable p) : Measurable fun v : X × X => (p v.1).real {v.2} := by
  let κ : Kernel (X × X) X := ⟨fun v => p v.1, hp.comp measurable_fst⟩
  have he : MeasurableSet {w : (X × X) × X | w.2 = w.1.2} :=
    measurableSet_eq_fun measurable_snd measurable_fst.snd
  have hfin (v : X × X) : IsFiniteMeasure (κ v) := by
    change IsFiniteMeasure (p v.1)
    infer_instance
  exact (Kernel.measurable_kernel_prodMk_left_of_finite he hfin).ennreal_toReal

namespace Enumeration

variable (a : Enumeration E)

/-- Only the first occurrence of each point contributes its mass. -/
def firstIn (s : Set X) (i : ℕ) (x : X) : Prop :=
  a.T i x ∈ s ∧ ∀ j, j < i → a.T j x ≠ a.T i x

theorem measurable_firstIn {s : Set X} (hs : MeasurableSet s) (i : ℕ) :
    MeasurableSet {x | a.firstIn s i x} := by
  unfold firstIn
  rw [ofPred_and, ofPred_forall]
  refine ((a.meas i) hs).inter (MeasurableSet.iInter fun j => ?_)
  by_cases hj : j < i
  · simp only [hj, true_implies]
    exact (measurableSet_eq_fun (a.meas j) (a.meas i)).compl
  · simp [hj]

/-- §1 enumeration convention, applied to the mass of a set in a fixed row. -/
theorem mass_by_first {p : Measure X} (x : X) (hp : ∀ᵐ z ∂p, E.r x z) (s : Set X) :
    p s = ∑' i, {v | a.firstIn s i v}.indicator (fun v => p {a.T i v}) x := by
  classical
  let A (i : ℕ) := {z | z = a.T i x ∧ a.firstIn s i x}
  have hm (i : ℕ) : MeasurableSet (A i) := by
    unfold A
    rw [ofPred_and]
    exact (measurableSet_singleton _).inter (MeasurableSet.const _)
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro z ⟨hi, hfi⟩ ⟨hj, hfj⟩
    have he := hi.symm.trans hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hfj.2 i h he
    · exact hfi.2 j h he.symm
  have hu : (⋃ i, A i) = s ∩ {z | E.r x z} := by
    ext z
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨i, rfl, hi⟩
      exact ⟨hi.1, (a.covers _ _).mpr ⟨i, rfl⟩⟩
    · rintro ⟨hz, hxz⟩
      have h := (a.covers x z).mp hxz
      refine ⟨Nat.find h, (Nat.find_spec h).symm, (Nat.find_spec h).symm ▸ hz, ?_⟩
      intro j hj he
      exact Nat.find_min h hj (he.trans (Nat.find_spec h))
  calc
    p s = p (⋃ i, A i) := by
      rw [hu, measure_inter_conull (show p {z | E.r x z}ᶜ = 0 from ae_iff.mp hp)]
    _ = ∑' i, p (A i) := measure_iUnion hd hm
    _ = _ := by
      refine tsum_congr fun i => ?_
      by_cases hi : a.firstIn s i x
      · rw [indicator_of_mem (show x ∈ {v | a.firstIn s i v} from hi)]
        have hA : A i = {a.T i x} := by ext z; simp [A, hi]
        rw [hA]
      · rw [indicator_of_notMem (show x ∉ {v | a.firstIn s i v} from hi)]
        have hA : A i = ∅ := by ext z; simp [A, hi]
        rw [hA, measure_empty]

end Enumeration

/-- Theorem C, §4. On the relation itself, the paper's entry condition and
the measurable-kernel formulation of probability rows are equivalent. -/
theorem measurable_iff_entries (a : Enumeration E) (p : X → Measure X)
    [∀ x, IsProbabilityMeasure (p x)] (hsupp : ∀ x, ∀ᵐ z ∂p x, E.r x z) :
    Measurable p ↔ Measurable (fun v : {v : X × X // E.r v.1 v.2} =>
      (p v.val.1).real {v.val.2}) := by
  constructor
  · exact fun hp => (measurable_atom_joint hp).comp measurable_subtypeVal
  · intro h
    have hat (i : ℕ) : Measurable fun x => p x {a.T i x} := by
      let f (x : X) : {v : X × X // E.r v.1 v.2} :=
        ⟨(x, a.T i x), (a.covers _ _).mpr ⟨i, rfl⟩⟩
      have hf : Measurable f := (measurable_id.prodMk (a.meas i)).subtype_mk
      have he : Measurable fun x => (p x).real {a.T i x} := h.comp hf
      convert he.ennreal_ofReal using 1
      exact funext fun x => (ofReal_measureReal (measure_ne_top (p x) {a.T i x})).symm
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have heq : (fun x => p x s) = fun x => ∑' i,
        {v | a.firstIn s i v}.indicator (fun v => p v {a.T i v}) x := by
      funext x
      rw [a.mass_by_first x (hsupp x) s]
      refine tsum_congr fun i => ?_
      by_cases hi : a.firstIn s i x <;> simp [hi]
    rw [heq]
    exact Measurable.tsum fun i => (hat i).indicator (a.measurable_firstIn hs i)

end InvariantSampling
