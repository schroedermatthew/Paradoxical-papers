import LampDimension.Block
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Prod

/-! # §2. The joint law when one block is refreshed

Only finite cylinders enter the construction. A product measure packages
their common laws, even when the set of label sites is uncountable. -/

noncomputable section
open scoped Classical
open Set MeasureTheory
namespace LampDimension.Local

variable {X L : Type} [MeasurableSpace L]

open ProbabilityTheory

abbrev fresh (X : Type) (ν : Measure L) := Measure.infinitePi fun _ : X => ν

def splice (P : X → Prop) (a b : X → L) (x : X) : L := if P x then a x else b x

theorem measurable_splice (P : X → Prop) :
    Measurable (fun z : (X → L) × (X → L) => splice P z.1 z.2) := by
  apply Measurable.of_eval
  intro x
  exact Measurable.ite measurable_const.setOf ((measurable_pi_apply x).comp measurable_fst)
    ((measurable_pi_apply x).comp measurable_snd)

variable (ν : Measure L) [IsProbabilityMeasure ν]

theorem independent (X : Type) :
    iIndepFun (fun x : X => fun w : X → L => w x) (fresh X ν) :=
  iIndepFun_infinitePi (X := fun _ w => w) (fun _ => measurable_id)

theorem splice_law (P : X → Prop) :
    ((fresh X ν).prod (fresh X ν)).map
      (fun z => splice P z.1 z.2) = fresh X ν := by
  let sw (x : X) (v : L × L) := if P x then v.1 else v.2
  let both (z : (X → L) × (X → L)) (i : X) := (z.1 i,z.2 i)
  let choose (z : X → L × L) (i : X) := sw i (z i)
  have mb : Measurable both := Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  have ms (i : X) : Measurable (sw i) := Measurable.ite measurable_const.setOf
    measurable_fst measurable_snd
  have mc : Measurable choose := Measurable.of_eval fun i => (ms i).comp (measurable_pi_apply i)
  have eq (x) : (ν.prod ν).map (sw x) = ν := by
    by_cases h : P x
    · simpa only [sw,h,ite_true] using (measurePreserving_fst (μ := ν) (ν := ν)).map_eq
    simpa only [sw,h,ite_false] using (measurePreserving_snd (μ := ν) (ν := ν)).map_eq
  change ((fresh X ν).prod (fresh X ν)).map (choose ∘ both) = _
  rw [← Measure.map_map mc mb]
  have law : ((fresh X ν).prod (fresh X ν)).map both = fresh X (ν.prod ν) :=
    Measure.infinitePi_prod_infinitePi _ (ν := fun _ : X => ν)
  rw [law]
  exact (Measure.infinitePi_map_pi (fun _ : X => ν.prod ν) ms).trans (by simp only [eq])

/-- The double integral from two independent completions equals the old
integral, as each site reads just one of the two independent coordinates. -/
theorem splice_average (P : X → Prop) (f : (X → L) → ℝ)
    (m : Measurable f) (bound : ∀ w, ‖f w‖ ≤ 1) :
    (∫ a, ∫ b, f (splice P a b) ∂fresh X ν ∂fresh X ν) =
      ∫ w, f w ∂fresh X ν := by
  let μ := fresh X ν
  let t (z : (X → L) × (X → L)) := splice P z.1 z.2
  have h : Integrable (f ∘ t) (μ.prod μ) :=
    (integrable_const (1 : ℝ)).mono (m.comp (measurable_splice P)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by simpa only [norm_one,Function.comp_apply] using bound (t z))
  refine (integral_prod (f ∘ t) h).symm.trans ?_
  have e := integral_map (μ := μ.prod μ) (measurable_splice P).aemeasurable
    m.aestronglyMeasurable
  have d : (μ.prod μ).map t = μ := splice_law ν P
  change (∫ w, f w ∂(μ.prod μ).map t) = _ at e
  rw [d] at e
  exact e.symm

/-- Independent labels indexed by the integer codes of a finite support
have the same law as the original labels on that support. -/
theorem restrict_law (S : Finset X) (c : X → ℕ) (inj : InjOn c ↑S) :
    (fresh ℕ ν).map (fun w => fun y : ↥S => w (c y.val)) =
      Measure.pi (fun _ : ↥S => ν) := by
  have h : Function.Injective (fun y : ↥S => c y.val) :=
    fun _ _ e => Subtype.ext (inj (Subtype.property _) (Subtype.property _) e)
  exact (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => ν) h).trans
    (Measure.infinitePi_eq_pi _)

end LampDimension.Local
