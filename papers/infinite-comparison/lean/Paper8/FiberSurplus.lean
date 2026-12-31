import Paper8.FiberRounding
import Mathlib.Data.Fintype.Sigma
import Mathlib.SetTheory.Cardinal.Finite

/-! §8.6. Replace each height by a stack of named potential moves.
Each position has a fixed group element and its occupancy is clopen. -/

open Set TopologicalSpace
open scoped Classical
namespace Paper8.Fiber
variable {Z H : Type} [MetricSpace Z] [CompactSpace Z] [ZeroDimensionalSpace Z]
    [Group H] [MulAction H Z] [ContinuousConstSMul H Z]

private lemma height_card {n : ℕ} (m a : Fin n → ℕ) (h : ∀ i, a i ≤ m i) :
    Fintype.card {v : Σ i, Fin (m i) // v.2.val < a v.1} = ∑ i, a i := by
  let e : {v : Σ i, Fin (m i) // v.2.val < a v.1} ≃ (Σ i, Fin (a i)) :=
    { toFun := fun v => ⟨v.val.1,⟨v.val.2.val,v.property⟩⟩
      invFun := fun w => ⟨⟨w.1,⟨w.2.val,w.2.isLt.trans_le (h w.1)⟩⟩,w.2.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e,Fintype.card_sigma]
  simp only [Fintype.card_fin]

theorem arrows [MeasurableSpace Z] [BorelSpace Z] (hn : NoInvariantProbability H Z) :
    ∃ (W : Type) (_ : Fintype W) (g : W → H) (live : Z → W → Prop),
      IsLocallyConstant live ∧ ∀ x,
        Fintype.card {w // live ((g w)⁻¹ • x) w} < Fintype.card {w // live x w} := by
  obtain ⟨n,t,h,hl,inc⟩ := surplus hn
  choose m hm using fun i => (hl i).range_finite.bddAbove
  let W := Σ i, Fin (m i)
  let g (w : W) := t w.1
  let live (z : Z) (w : W) := w.2.val < h w.1 z
  refine ⟨W,inferInstance,g,live,Selection.vector_lc live
    (fun w => (hl w.1).comp (fun k => w.2.val < k)),fun x => ?_⟩
  have h₁ := height_card m (fun i => h i ((t i)⁻¹ • x))
    (fun i => hm i (mem_range_self _))
  have h₂ := height_card m (fun i => h i x) (fun i => hm i (mem_range_self _))
  rw [← Nat.card_eq_fintype_card] at h₁ h₂
  simp only [← @Nat.card_eq_fintype_card]
  exact h₁.trans_lt ((inc x).trans_eq h₂.symm)

end Paper8.Fiber
