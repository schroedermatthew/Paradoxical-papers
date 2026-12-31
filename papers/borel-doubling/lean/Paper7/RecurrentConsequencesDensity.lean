import Paper7.RecurrentConsequencesCopies
import Paper7.Compression

/-! # Paper 7, §2.1. Dense images on small amplifications of a minimal action -/

noncomputable section
open Function Set Classical TopologicalSpace
open scoped Paper7.Auto
namespace Paper7

namespace Copies
variable {G X : Type} [Group G] [MulAction G X] [TopologicalSpace X] {m n : ℕ}

theorem minimal [MulAction.IsMinimal G X] (p : X × Fin m) :
    Dense (range (fun a : G × Equiv.Perm (Fin m) => a • p)) := by
  rintro ⟨x,i⟩
  let tag := fun y : X => (y,i)
  have ct : Continuous tag := continuous_id.prodMk continuous_const
  have sub : MulAction.orbit G p.1 ⊆
      tag ⁻¹' closure (range (fun a : G × Equiv.Perm (Fin m) => a • p)) := by
    rintro _ ⟨g,rfl⟩
    exact subset_closure ⟨(g,Equiv.swap p.2 i),Prod.ext rfl (Equiv.swap_apply_left _ _)⟩
  exact closure_minimal sub (isClosed_closure.preimage ct) (MulAction.dense_orbit G p.1 x)

variable [Countable G] [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [MetrizableSpace X]
  [ContinuousConstSMul G X]

theorem amplified_threshold (h : ClopenEquiv G X (n+1) n)
    (lower : ∀ k, 1 ≤ k → k < n → ¬ Packs G X (k+1) k) (hm : 1 ≤ m) :
    Packs (G × Equiv.Perm (Fin m)) (X × Fin m) 2 1 ↔ n ≤ m := by
  rw [packs_iff,mul_one,mul_comm m 2]
  exact doubling_threshold h lower hm

theorem dense [MulAction.IsMinimal G X] (h : ClopenEquiv G X (n+1) n)
    (lower : ∀ k, 1 ≤ k → k < n → ¬ Packs G X (k+1) k) (hm : 1 ≤ m) (small : m < n) :
    Exceptional.DenseImages (G × Equiv.Perm (Fin m)) (X × Fin m) := by
  let : MetricSpace X := metrizableSpaceMetric X
  let : StandardBorelSpace X := by infer_instance
  have hg (a : G × Equiv.Perm (Fin m)) : Measurable (fun p : X × Fin m => a • p) :=
    (continuous_const_smul a).measurable
  have no : ¬ Packs (G × Equiv.Perm (Fin m)) (X × Fin m) 2 1 :=
    fun hp => small.not_ge ((amplified_threshold h lower hm).mp hp)
  intro f mf hi S move
  obtain ⟨w,fin,reg,_,he⟩ := Lists.first_move hg mf (S := S) move
  have eq : (fun p => w p • p) = f := funext he
  rw [← eq] at hi ⊢
  exact dense_range_of_no_doubling hg minimal no w fin reg hi

end Copies
end Paper7
