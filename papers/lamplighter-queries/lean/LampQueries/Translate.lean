import LampQueries.Spectrum

/-! # §2. Reindex the Walsh expansion by left multiplication -/
open Finset MeasureTheory
open scoped Classical
noncomputable section
namespace LampQueries.Walsh

theorem push_cancel (g : W) (d : Sample) : push g⁻¹ (push g d) = d := by
  apply Subtype.ext
  simp only [push,image_image,Function.comp_def,inv_mul_cancel_left,image_id']

theorem push_inj (g : W) : Function.Injective (push g) :=
  Function.LeftInverse.injective (push_cancel g)

theorem χ_push (g : W) (d : Sample) (x : X) :
    χ (push g d).val x = χ d.val (act g⁻¹ x) := by
  simp only [push,χ,act,inv_inv]
  rw [prod_image (Set.injOn_of_injective (mul_right_injective g))]

namespace Spectrum
variable {F : Finset W} {f : X → ℂ} (s : Spectrum F f)

def reindex (g : W) (d : Sample) :=
  if push g⁻¹ d ∈ s.S then s.b (push g⁻¹ d) else 0

theorem transfer {β : Type} [AddCommMonoid β] (g : W) (T : Finset Sample)
    (sub : s.S.image (push g) ⊆ T)
    (q : Sample → ℂ → β) (z : ∀ d, q d 0 = 0) :
    ∑ d ∈ T, q d (s.reindex g d) = ∑ d ∈ s.S, q (push g d) (s.b d) := by
  rw [← sum_subset sub, sum_image (Set.injOn_of_injective (push_inj g))]
  · refine sum_congr rfl fun d h => ?_
    simp [reindex,push_cancel,h]
  intro d _ n
  have miss : push g⁻¹ d ∉ s.S := fun p => n (mem_image.mpr
    ⟨_,p,by simpa using push_cancel g⁻¹ d⟩)
  simp [reindex,miss,z]

theorem reindexed (g : W) {T : Finset Sample} (sub : s.S.image (push g) ⊆ T) (x : X) :
    poly T Subtype.val (s.reindex g) x = f (act g⁻¹ x) - mean f := by
  rw [← s.repr]
  unfold poly
  rw [s.transfer g T sub (fun d z => z * χ d.val x) (by simp)]
  simp_rw [χ_push]

theorem scale (g : W) {T : Finset Sample} (sub : s.S.image (push g) ⊆ T) :
    ∑ d ∈ T, ‖s.reindex g d‖^2 = variance f :=
  (s.transfer g T sub (fun _ z => ‖z‖^2) (by simp)).trans s.total

theorem events (g : W) {T : Finset Sample} (sub : s.S.image (push g) ⊆ T)
    (A : Sample → Prop) :
    variance f * s.law.prob (fun i => A (push g i.val)) =
      ∑ i ∈ T, if A i then ‖s.reindex g i‖^2 else 0 := by
  rw [s.transfer g T sub (fun d z => if A d then ‖z‖^2 else 0) (by simp)]
  exact s.masses (A ∘ push g)

theorem one (d : Sample) : push 1 d = d := by
  apply Subtype.ext
  simp [push]

theorem difference (g : W) {T : Finset Sample} (left : s.S.image (push 1) ⊆ T)
    (right : s.S.image (push g) ⊆ T) :
    ∑ d ∈ T, ‖s.reindex 1 d - s.reindex g d‖^2 =
      square (fun x => f (act g x) - f x) := by
  let b := fun d => s.reindex 1 d - s.reindex g d
  have eq (x : X) : poly T Subtype.val b (act g x) = f (act g x) - f x := by
    have diff (y) : poly T Subtype.val b y =
        poly T Subtype.val (s.reindex 1) y - poly T Subtype.val (s.reindex g) y := by
      simp [poly,b,sub_mul]
    rw [diff,s.reindexed _ left,s.reindexed _ right,inv_one,move_one,← move_mul,
      inv_mul_cancel,move_one,sub_sub_sub_cancel_right]
  have m : Measurable (poly T Subtype.val b) := by
    exact Finset.measurable_fun_sum T fun i _ => measurable_const.mul (mχ _)
  rw [← pythagoras T Subtype.val b Subtype.val_injective]
  unfold square
  simp_rw [← eq]
  have a := integral_map (μ := ν) (preserves g).measurable.aemeasurable
    (m.norm.pow_const 2).aestronglyMeasurable
  rw [(preserves g).map_eq] at a
  exact a

end Spectrum
end LampQueries.Walsh
