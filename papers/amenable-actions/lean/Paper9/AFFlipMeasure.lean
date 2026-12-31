import Paper9.AFFlipChanges
import Paper9.WorldHaar
import Paper9.BitExampleBase
import Mathlib.MeasureTheory.Measure.Prod

/-! Normalized Haar measure on binary sequences is invariant
under all bit translations. Integrating on the second factor
proves invariance under any continuous skew change. -/

open Set MeasureTheory Topology Filter TopologicalSpace
open scoped Classical
noncomputable section
namespace Paper9.AFFlip

open Measure

def prob : Measure A := haarMeasure ⟨⟨univ,isCompact_univ⟩,by simp⟩

instance : IsProbabilityMeasure prob := ⟨haarMeasure_self⟩
instance : prob.IsMulLeftInvariant := by unfold prob; infer_instance

lemma invariant (g : Skew) (S : Set X) (m : MeasurableSet S) :
    (prob.prod prob) ((fun x : X => g • x) ⁻¹' S) = (prob.prod prob) S := by
  rw [Measure.prod_apply ((continuous_const_smul g).measurable m),Measure.prod_apply m]
  refine Eq.trans ?_ ((measurePreserving_mul_left prob g.shift).lintegral_comp
    (measurable_measure_prodMk_left (ν := prob) m))
  apply lintegral_congr
  intro a
  exact (measurePreserving_mul_left prob (g.mask a)).measure_preimage
    ((measurable_const.prodMk measurable_id m :
      MeasurableSet (Prod.mk (g.shift*a) ⁻¹' S))).nullMeasurableSet

instance (g : Skew) : SMulInvariantMeasure (generated g) X (prob.prod prob) :=
  ⟨fun u S h => invariant u.val S h⟩

theorem perfect : PerfectSpace A := by
  refine ⟨preperfect_iff_nhds.mpr ?_⟩
  intro x _ U h
  obtain ⟨W,w,o,m⟩ := mem_nhds_iff.mp h
  obtain ⟨F,u,hf,s⟩ := isOpen_pi_iff.mp o x m
  obtain ⟨k,hk⟩ := Infinite.exists_notMem_finset F
  obtain ⟨v,hv⟩ := exists_ne (x k)
  refine ⟨Function.update x k v,⟨w (s ?_),mem_univ _⟩,?_⟩
  · intro i hi
    rw [Function.update_of_ne (show i ≠ k from fun e => hk (e ▸ hi))]
    exact (hf i hi).2
  intro eq
  exact hv (by simpa using congrFun eq k)

theorem positive : ∃ U : Set A, IsOpen U ∧ Dense U ∧ prob Uᶜ ≠ 0 := by
  let : MetricSpace A := metrizableSpaceMetric A
  have : PerfectSpace A := perfect
  have hm : MulAction.IsMinimal A A := by
    refine ⟨fun x y => subset_closure ?_⟩
    exact ⟨y*x⁻¹,inv_mul_cancel_right _ _⟩
  have : SMulInvariantMeasure A A prob :=
    ⟨fun g S h => (measurePreserving_mul_left prob g).measure_preimage h.nullMeasurableSet⟩
  exact Bits.dense_small hm prob

end Paper9.AFFlip
