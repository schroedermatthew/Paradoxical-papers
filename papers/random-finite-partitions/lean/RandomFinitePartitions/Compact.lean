import RandomFinitePartitions.TicketOrder
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # §2.2. One joint law for all finite rational rows

The comparison events depend on two coordinates. They are clopen, so their
probabilities vary continuously in the weak topology. Compactness extends
the inequalities from every finite family to the countable product.
-/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical
noncomputable section
namespace RandomFinitePartitions.Coupling

open Fixed ProbabilityTheory

theorem clopen (p q : Report) : IsClopen (verdict p q) := by
  have m : Continuous fun x : Draw => ((x p).val,(x q).val) :=
    (continuous_subtypeVal.comp (continuous_apply p)).prodMk
      (continuous_subtypeVal.comp (continuous_apply q))
  exact (show IsClopen {a : C × C | a.1 ≠ a.2} from
    ⟨isClosed_discrete _,isOpen_discrete _⟩).preimage m

theorem continuous_chance (p q : Report) :
    Continuous fun μ : ProbabilityMeasure Draw => μ.toMeasure.real (verdict p q) := by
  have h := (clopen p q).continuous_indicator (continuous_const (y := (1:ℝ)))
  have m := ProbabilityMeasure.continuous_integral_of_continuous_of_compactSpace h
  simpa only [integral_indicator (clopen p q).isOpen.measurableSet,setIntegral_const,
    smul_eq_mul,mul_one] using m

theorem joint : ∃ μ : ProbabilityMeasure Draw,
    ∀ p q : Report, μ.toMeasure.real (verdict p q) ≤ loss p q := by
  let A (i : Report × Report) :=
    {μ : ProbabilityMeasure Draw | μ.toMeasure.real (verdict i.1 i.2) ≤ loss i.1 i.2}
  have closed (i) : IsClosed (A i) := isClosed_le (continuous_chance _ _) continuous_const
  have ok (F : Finset (Report × Report)) : (univ ∩ ⋂ i ∈ F, A i).Nonempty := by
    obtain ⟨n,d,e⟩ := finite_orders (F.image Prod.fst ∪ F.image Prod.snd)
    have m : Measurable d := measurable_of_countable _
    let μ := uniformOn (univ : Set (Orders n))
    refine ⟨⟨μ.map d,(Measure.isProbabilityMeasure_map_iff m.aemeasurable).mpr inferInstance⟩,trivial,
      mem_iInter₂.mpr fun i hi => ?_⟩
    change (μ.map d).real (verdict i.1 i.2) ≤ _
    rw [measureReal_def,Measure.map_apply m (clopen _ _).isOpen.measurableSet]
    exact e _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)) _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
  obtain ⟨μ,_,h⟩ := isCompact_univ.inter_iInter_nonempty A closed ok
  exact ⟨μ,fun p q => mem_iInter.mp h (p,q)⟩

def source : Source where
  Ω := Draw
  μ := joint.choose.toMeasure

theorem specification (p q : Report) :
    source.μ.real (verdict p q) ≤ loss p q := joint.choose_spec _ _

theorem draw_measurable : Measurable fun z : Draw × Report => (z.1 z.2).val :=
  measurable_from_prod_countable_left fun p =>
    (show Measurable fun x : Draw => (x p).val from measurable_subtypeVal.comp (measurable_pi_apply p))

end RandomFinitePartitions.Coupling
