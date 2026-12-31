import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Paper7.BundleMeasureBase

/-!
# Paper 7. Length on a countable interval bundle

Restrict counting measure times Lebesgue measure to the bundle. On a set
contained in one fiber its measure is just the length of the projection
onto the real coordinate.
-/

noncomputable section
open Function Set MeasureTheory
open scoped ENNReal

namespace Paper7.Bundle

variable {I : Type} [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]

def length (w : I → ℝ) : Measure (Point I w) :=
  Measure.comap Subtype.val ((Measure.count (α := I)).prod (volume : Measure ℝ))

theorem embedding (w : I → ℝ) :
    MeasurableEmbedding (Subtype.val : Point I w → I × ℝ) := by
  refine MeasurableEmbedding.subtypeVal (s := {p : I × ℝ | 0 ≤ p.2 ∧ p.2 < w p.1}) ?_
  change MeasurableSet ({p : I × ℝ | 0 ≤ p.2} ∩ {p | p.2 < w p.1})
  exact (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd ((measurable_of_countable w).comp measurable_fst))

theorem length_eq {w : I → ℝ} {s : Set (Point I w)} (hs : MeasurableSet s) :
    length w s = ∑' i : I, volume (Prod.mk i ⁻¹' (Subtype.val '' s)) := by
  rw [length,(embedding w).comap_apply,
    Measure.prod_apply ((embedding w).measurableSet_image.mpr hs),lintegral_count]

theorem total (w : I → ℝ) (pos : ∀ i, 0 < w i) (sum : Summable w) :
    length w univ = ENNReal.ofReal (∑' i, w i) := by
  rw [length_eq MeasurableSet.univ,ENNReal.ofReal_tsum_of_nonneg (fun i => (pos i).le) sum]
  apply tsum_congr
  intro i
  have e : Prod.mk i ⁻¹' (Subtype.val '' (univ : Set (Point I w))) = Ico 0 (w i) := by
    ext x
    constructor
    · rintro ⟨a,_,ha⟩
      exact (show (0 ≤ (i,x).2 ∧ (i,x).2 < w (i,x).1) from ha ▸ a.property)
    · intro hx
      exact ⟨⟨(i,x),hx⟩,mem_univ _,rfl⟩
  rw [e,Real.volume_Ico,sub_zero]

theorem fiber {w : I → ℝ} {s : Set (Point I w)} (hs : MeasurableSet s)
    (i : I) (hi : ∀ x ∈ s, x.val.1 = i) :
    length w s = volume ((fun x : Point I w => x.val.2) '' s) := by
  rw [length_eq hs,tsum_eq_single i]
  · congr 1
    ext y
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨x,hx,congrArg Prod.snd h⟩
    · rintro ⟨x,hx,h⟩
      exact ⟨x,hx,Prod.ext (hi x hx) h⟩
  · intro j hj
    have e : Prod.mk j ⁻¹' (Subtype.val '' s) = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro y ⟨x,hx,h⟩
      exact hj ((congrArg Prod.fst h).symm.trans (hi x hx))
    rw [e,measure_empty]

/-- A constant vertical displacement on a piece with fixed input and
output labels preserves its length. -/
theorem translate {w : I → ℝ} {s : Set (Point I w)} (hs : MeasurableSet s)
    {f : Point I w → Point I w} (hm : Measurable f) (hf : Involutive f)
    (i j : I) (d : ℝ) (hi : ∀ x ∈ s, x.val.1 = i)
    (hj : ∀ x ∈ s, (f x).val.1 = j)
    (hd : ∀ x ∈ s, (f x).val.2 - x.val.2 = d) :
    length w (f ⁻¹' s) = length w s := by
  have hpre : ∀ y ∈ f ⁻¹' s, y.val.1 = j := by
    intro y hy
    simpa only [hf y] using hj (f y) hy
  let v := fun x : Point I w => x.val.2
  have e : v '' (f ⁻¹' s) = (fun x : ℝ => x + (-d)) ⁻¹' (v '' s) := by
    ext t
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨f y,hy,?_⟩
      have h := hd (f y) hy
      rw [hf y] at h
      unfold v
      linarith
    · rintro ⟨x,hx,he⟩
      refine ⟨f x,show f (f x) ∈ s by rw [hf x]; exact hx,?_⟩
      have h := hd x hx
      change x.val.2 = t + -d at he
      unfold v
      linarith
  rw [fiber (hm hs) j hpre,fiber hs i hi]
  change volume (v '' (f ⁻¹' s)) = volume (v '' s)
  rw [e,measure_preimage_add_right]

end Paper7.Bundle
