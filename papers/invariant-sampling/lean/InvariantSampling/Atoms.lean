import InvariantSampling.Variation
import InvariantSampling.Sides

/-!
# Theorem C, §§4–5. Variation on a countable class

The measurable-set definition of variation is exactly the ℓ¹ distance
of the rows. For the reverse inequality use the part of the class on
which the first row has at least as much mass as the second.
-/

open MeasureTheory Set
open scoped ENNReal

namespace InvariantSampling

variable {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
  {C : Set X} {p q : Measure X} [IsProbabilityMeasure p] [IsProbabilityMeasure q]

/-- Sum the masses at each point of C once, after intersecting with s. -/
theorem atom_sum_on (hC : C.Countable) (hp : ∀ᵐ z ∂p, z ∈ C) (s : Set X) :
    HasSum (fun z : C => p.real ({z.val} ∩ s)) (p.real s) := by
  have hc : p Cᶜ = 0 := ae_iff.mp hp
  have he : (∑' z : C, (p.restrict s) {z.val}) = p s := by
    calc
      _ = (p.restrict s) C := tsum_measure_preimage_singleton (f := id) hC
        (fun z _ => measurableSet_singleton z)
      _ = p s := by rw [Measure.restrict_apply hC.measurableSet, inter_comm, measure_inter_conull hc]
  have hfin : (∑' z : C, (p.restrict s) {z.val}) ≠ ∞ := by rw [he]; exact measure_ne_top p s
  have hs := ENNReal.hasSum_toReal hfin
  rw [← ENNReal.tsum_toReal_eq (fun z : C => measure_ne_top (p.restrict s) {z.val}), he] at hs
  simpa only [Measure.restrict_apply (measurableSet_singleton _), measureReal_def] using hs

/-- The one-sided test is the sum of signed point differences on s
minus the corresponding sum outside s. The total difference vanishes. -/
private theorem signed_test_sum (hC : C.Countable) (hp : ∀ᵐ z ∂p, z ∈ C)
    (hq : ∀ᵐ z ∂q, z ∈ C) (s : Set X) :
    HasSum (fun z : C =>
      2 * (p.real ({z.val} ∩ s) - q.real ({z.val} ∩ s)) -
        (p.real {z.val} - q.real {z.val})) (2 * (p.real s - q.real s)) := by
  have h := ((atom_sum_on hC hp s).sub (atom_sum_on hC hq s)).mul_left 2
  have h₀ : HasSum (fun z : C => p.real {z.val} - q.real {z.val}) 0 := by
    simpa using (atom_sum_on hC hp univ).sub (atom_sum_on hC hq univ)
  simpa only [sub_zero] using h.sub h₀

/-- §§4–5. The norm used for a pair of probability rows is their full
ℓ¹ distance, with no factor of one half. -/
theorem variation_eq_sum_atoms (hC : C.Countable) (hp : ∀ᵐ z ∂p, z ∈ C)
    (hq : ∀ᵐ z ∂q, z ∈ C) :
    variation p q = ∑' z : C, |p.real {z.val} - q.real {z.val}| := by
  have hs : HasSum (fun z : C => p.real {z.val} - q.real {z.val}) 0 := by
    simpa using (atom_sum_on hC hp univ).sub (atom_sum_on hC hq univ)
  have ha := hs.summable.abs.hasSum
  refine le_antisymm (variation_le fun s _ => ?_) ?_
  · refine hasSum_le (fun z => ?_) (signed_test_sum hC hp hq s) ha
    by_cases hz : z.val ∈ s
    · rw [singleton_inter_of_mem hz]
      linarith only [le_abs_self (p.real {z.val} - q.real {z.val})]
    · rw [singleton_inter_of_notMem hz]
      simp only [measureReal_empty]
      linarith only [neg_le_abs (p.real {z.val} - q.real {z.val})]
  · let A := {z ∈ C | 0 ≤ p.real {z} - q.real {z}}
    have hA : MeasurableSet A := (hC.mono (show A ⊆ C from fun _ hz => hz.1)).measurableSet
    refine le_trans ?_ (test_le p q hA)
    refine hasSum_le (fun z => ?_) ha (signed_test_sum hC hp hq A)
    by_cases hz : 0 ≤ p.real {z.val} - q.real {z.val}
    · have hmem : z.val ∈ A := ⟨z.property, hz⟩
      rw [abs_of_nonneg hz, singleton_inter_of_mem hmem]
      linarith
    · have hmem : z.val ∉ A := fun h => hz h.2
      rw [abs_of_neg (lt_of_not_ge hz), singleton_inter_of_notMem hmem]
      simp

omit [MeasurableSingletonClass X] in
/-- The enumerating maps identify the precise countable set used in each row. -/
theorem Enumeration.countable_class {E : Setoid X} (a : Enumeration E) (x : X) :
    {z | E.r x z}.Countable := by
  have he : {z | E.r x z} = range (fun i => a.T i x) := Set.ext fun z => a.covers x z
  rw [he]
  exact countable_range _

/-- Related points have the same class, so the same sum applies to both rows. -/
theorem variation_eq_class_sum {E : Setoid X} (a : Enumeration E) {x y : X}
    (hxy : E.r x y) (hp : ∀ᵐ z ∂p, E.r x z) (hq : ∀ᵐ z ∂q, E.r y z) :
    variation p q = ∑' z : {z // E.r x z}, |p.real {z.val} - q.real {z.val}| :=
  variation_eq_sum_atoms (a.countable_class x) hp (hq.mono fun _ hz => E.trans hxy hz)

end InvariantSampling
