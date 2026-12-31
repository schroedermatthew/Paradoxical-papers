import LampSpeed.WalkDefs

/-! Splitting the first letter from the independent tail. Invariance of
the product measure only needs invariance for each individual step. -/

open MeasureTheory Set ProbabilityTheory
noncomputable section
namespace LampSpeed.Walk

variable {I X : Type} [MeasurableSpace I] [MeasurableSpace X]
  (μ : Measure X) (ν : Measure I) [IsProbabilityMeasure ν]

def tail (w : ℕ → I) : ℕ → I := fun n => w (n+1)

theorem tail_preserving :
    MeasurePreserving (tail (I := I)) (iid ν) (iid ν) :=
  ⟨by unfold tail; fun_prop,
    Measure.map_infinitePi_infinitePi_of_inj (f := Nat.succ) (P := fun _ : ℕ => ν)
      Nat.succ_injective⟩

theorem split_preserving :
    MeasurePreserving (fun w : ℕ → I => (w 0, tail w)) (iid ν) (ν.prod (iid ν)) := by
  have h : iIndepFun (fun i (w : ℕ → I) => w i) (iid ν) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ => id) fun _ => measurable_id
  have hd : Disjoint ({0} : Set ℕ) {i | 0 < i} := by
    rw [Set.disjoint_singleton_left]; simp
  have hi := h.indepFun_set _ _ hd (fun i => measurable_pi_apply i)
  have h0 : Measurable (fun w : ℕ → I => w 0) := measurable_pi_apply _
  have ht := tail_preserving ν
  have hi' : IndepFun (fun w : ℕ → I => w 0) tail (iid ν) :=
    hi.comp (φ := fun w : ({0} : Set ℕ) → I => w ⟨0, rfl⟩)
      (ψ := fun (w : {i : ℕ // 0 < i} → I) (n : ℕ) => w ⟨n+1, Nat.succ_pos n⟩)
      (measurable_pi_apply _) (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
  refine ⟨h0.prodMk ht.measurable, ?_⟩
  rw [hi'.map_prod_eq_prod_map_map h0.aemeasurable ht.measurable.aemeasurable,
    ht.map_eq, Measure.infinitePi_map_eval]

variable [Countable I] [MeasurableSingletonClass I] [IsProbabilityMeasure μ]
  (T : I → X → X) (hT : ∀ i, MeasurePreserving (T i) μ μ)

include hT in
theorem skew_preserving :
    MeasurePreserving (skew T) (law μ ν) (law μ ν) := by
  have ms : Measurable (fun p : I × X => T p.1 p.2) :=
    measurable_from_prod_countable_right fun i => (hT i).measurable
  have hm : Measurable (skew T) :=
    (ms.comp (((measurable_pi_apply 0).comp measurable_snd).prodMk measurable_fst)).prodMk
      ((tail_preserving ν).measurable.comp measurable_snd)
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hm hs), Measure.prod_apply_symm hs,
    ← (tail_preserving ν).lintegral_comp (measurable_measure_prodMk_right hs)]
  refine lintegral_congr fun w => ?_
  exact (hT (w 0)).measure_preimage (measurable_prodMk_right (y := tail w) hs).nullMeasurableSet

end LampSpeed.Walk
