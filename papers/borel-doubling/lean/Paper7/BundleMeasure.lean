import Paper7.BundleMeasureLength

/-!
# Paper 7. A common invariant probability on the interval bundle

Split a measurable set by input label, output label and displacement.
There are countably many pieces, and each piece preserves length by
translation. The normalization is independent of the involution.
-/

noncomputable section
open Function Set MeasureTheory
open scoped ENNReal

namespace Paper7.Bundle

variable {I : Type} [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]

theorem preserves_length {w : I → ℝ} (f : Point I w → Point I w)
    (hm : Measurable f) (hf : Involutive f)
    (hd : ∃ D : Set ℝ, D.Countable ∧ ∀ x, (f x).val.2 - x.val.2 ∈ D) :
    MeasurePreserving f (length w) (length w) := by
  obtain ⟨D,hD,disp⟩ := hd
  let : Countable D := hD.to_subtype
  let label : Point I w → I × I × D :=
    fun x => (x.val.1,(f x).val.1,⟨(f x).val.2 - x.val.2,disp x⟩)
  have ml : Measurable label := by
    have mp : Measurable (fun x : Point I w => x.val.1) := measurable_subtypeVal.fst
    have mr : Measurable (fun x : Point I w => x.val.2) := measurable_subtypeVal.snd
    exact mp.prodMk ((mp.comp hm).prodMk (((mr.comp hm).sub mr).subtype_mk))
  refine ⟨hm,?_⟩
  ext s hs
  let piece (a : I × I × D) := s ∩ label ⁻¹' {a}
  have cover : s = ⋃ a, piece a := by
    ext x
    exact ⟨fun hx => mem_iUnion.mpr ⟨label x,hx,rfl⟩,fun hx =>
      (mem_iUnion.mp hx).elim fun _ hy => hy.1⟩
  have meas (a) : MeasurableSet (piece a) := hs.inter (ml (MeasurableSet.singleton _))
  have disj : Pairwise (Disjoint on piece) := by
    intro a b ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact ne ((show label x = a from hx.2).symm.trans hy.2)
  have pre : Pairwise (Disjoint on fun a => f ⁻¹' piece a) := by
    intro a b ne
    exact Set.disjoint_left.mpr fun x hx hy => Set.disjoint_left.mp (disj ne) hx hy
  rw [Measure.map_apply hm hs,cover,preimage_iUnion,measure_iUnion pre (fun a => hm (meas a)),
    measure_iUnion disj meas]
  apply tsum_congr
  intro a
  apply translate (meas a) hm hf a.1 a.2.1 a.2.2.val
  · exact fun x hx => congrArg Prod.fst (show label x = a from hx.2)
  · exact fun x hx => congrArg (fun t : I × I × D => t.2.1) (show label x = a from hx.2)
  · exact fun x hx => congrArg (fun t : I × I × D => t.2.2.val) (show label x = a from hx.2)

/-- Normalize total length once for all Borel involutions having only
countably many real displacements. -/
theorem probability [Nonempty I] (w : I → ℝ) (pos : ∀ i, 0 < w i) (sum : Summable w) :
    ∃ μ : Measure (Point I w), IsProbabilityMeasure μ ∧
      ∀ f : Point I w → Point I w, Measurable f → Function.Involutive f →
        (∃ D : Set ℝ, D.Countable ∧ ∀ x, (f x).val.2 - x.val.2 ∈ D) →
        MeasurePreserving f μ μ := by
  let c := ENNReal.ofReal (∑' i, w i)
  have hp : 0 < ∑' i, w i := sum.tsum_pos (fun i => (pos i).le)
    (Classical.arbitrary I) (pos _)
  refine ⟨c⁻¹ • length w,⟨?_⟩,fun f hm hf hd =>
    (preserves_length f hm hf hd).smul_measure c⁻¹⟩
  rw [smul_apply,smul_eq_mul,total w pos sum]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

end Paper7.Bundle
