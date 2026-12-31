import Paper7.MarkExtend
import Paper7.MarkSchedule
import Paper7.LayerGroup
import Paper7.LayerRecursion

/-! # Paper 7, §14.4. The free-part partition theorem and its application

This is the equal-factor case of Marks's theorem [Mar17, Theorem 1.2].
The factors can be arbitrary countable groups. The application uses
the explicit self-similar group of §14.3.
-/

noncomputable section
open Function Set Classical Paper7.Layer
namespace Paper7.MarksGame
variable {I G H : Type} [Group G] [Group H] [Countable G] [Countable H] [Countable I]
  [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I]

theorem free_partition (e : ProductOf I H ≃* G) (p : free G → I) (hp : Measurable p) :
    ∃ i : I, ∃ φ : free H → free G, Continuous φ ∧ Injective φ ∧
      (∀ a : H, ∀ z, φ (a • z) = factorMap e i a • φ z) ∧ ∀ z, p (φ z) = i := by
  obtain ⟨q,mq,agree,go⟩ := extend_partition e p hp
  obtain ⟨i,F,c,inj,eq,cell⟩ := full_shift e q (fun i => mq (measurableSet_singleton i))
  have h (x : free H) : F x.val ∈ free G := by
    apply go i
    · intro a
      exact (congrArg q (eq a x.val).symm).trans (cell _)
    · intro a ha fixed
      exact x.property a ha (inj ((eq a x.val).trans fixed))
  let φ : free H → free G := fun x => ⟨F x.val,h x⟩
  exact ⟨i,φ,(c.comp continuous_subtypeVal).subtype_mk _,
    fun x y he => Subtype.ext (inj (congrArg Subtype.val he)),
    fun a z => Subtype.ext (eq a z.val),fun z => (agree (φ z)).symm.trans (cell _)⟩

end Paper7.MarksGame

namespace Paper7.Layer
variable {n : ℕ} [NeZero n]

theorem branch_partition (n : ℕ) [NeZero n] : Partition (branchMap (n := n)) := by
  intro p hp
  obtain ⟨i,φ,c,inj,eq,cell⟩ := MarksGame.free_partition (selfSimilar n) p hp
  refine ⟨i,φ,c,inj,fun a z => ?_,cell⟩
  rw [eq]
  exact congrArg (fun g : TreeGroup n => g • φ z) (selfSimilar_of i a)

theorem successive_layers {p : List (Fin (n+1)) → free (TreeGroup n) → Fin (n+1)}
    {ok : List (Fin (n+1)) → free (TreeGroup n) → Prop} (h : Choice branchMap p ok) :
    Nonempty (Realization branchMap p ok) :=
  choose_layers (branch_partition n) h

end Paper7.Layer
