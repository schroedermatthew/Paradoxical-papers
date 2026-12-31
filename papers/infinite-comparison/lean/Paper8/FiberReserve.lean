import Paper8.FiberClopen
import Mathlib.Data.Fintype.Sum

/-! §8.6. A strict surplus at every vertex leaves room for an
extra copy. Each live outgoing arrow has a named target position.
Each unoccupied incoming position is available for the identity.
Choose an injection into these two sets of positions locally. -/

open TopologicalSpace
open scoped Classical
namespace Paper8.Fiber.Selection
variable {Z H W : Type} [MetricSpace Z] [CompactSpace Z] [ZeroDimensionalSpace Z]
    [Group H] [MulAction H Z] [ContinuousConstSMul H Z] [Fintype W]

def available (a b : W → Prop) (p : W × Bool) :=
  if p.2 then a p.1 else ¬ b p.1

private theorem reserve (a b : W → Prop)
    (h : Fintype.card {w // b w} < Fintype.card {w // a w}) :
    ∃ f : W ⊕ Unit ↪ W × Bool, ∀ i, available a b (f i) := by
  let J := {w // a w} ⊕ {w // ¬ b w}
  have bound : Fintype.card (W ⊕ Unit) ≤ Fintype.card J := by
    unfold J
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_subtype_compl,Fintype.card_unit]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le bound
  let r : J → W × Bool := Sum.elim (fun x => (x.val,true)) (fun x => (x.val,false))
  have inj : Function.Injective r := by
    rintro (a|a) (b|b) eq <;> simp [r] at eq
    · exact congrArg Sum.inl (Subtype.ext eq)
    · exact congrArg Sum.inr (Subtype.ext eq)
  refine ⟨e.trans ⟨r,inj⟩,fun i => ?_⟩
  change available a b (r (e i))
  cases e i with
  | inl w => exact w.property
  | inr w => exact w.property

theorem compress_arrows (g : W → H) (live : Z → W → Prop)
    (lc : IsLocallyConstant live)
    (big : ∀ x, Fintype.card {w // live ((g w)⁻¹ • x) w} < Fintype.card {w // live x w}) :
    Nonempty (Packing H Z (W ⊕ Unit) W) := by
  let incoming (x : Z) (w : W) := live ((g w)⁻¹ • x) w
  have hl : IsLocallyConstant incoming := vector_lc incoming fun w =>
    (lc.comp_continuous (continuous_const_smul _)).comp (fun a => a w)
  let choice := W ⊕ Unit ↪ W × Bool
  let U (f : choice) := {x | ∀ i, available (live x) (incoming x) (f i)}
  have op (f : choice) : IsOpen (U f) := by
    have h := lc.comp₂ hl (fun a b => ∀ i, available a b (f i))
    simpa only [eq_iff_iff,iff_true] using (h.isClopen_fiber True).2
  obtain ⟨c,hc,h⟩ := clopen_pick U op (fun x => reserve _ _ (big x))
  let go (p : W × Bool) := if p.2 then g p.1 else 1
  have used (x : Z) (i : W ⊕ Unit) :
      (live ((g (c x i).1)⁻¹ • go (c x i) • x) (c x i).1 ↔ (c x i).2 = true) := by
    have hh : available (live x) (incoming x) (c x i) := h x i
    unfold available at hh
    unfold go
    split
    · rename_i eq
      rw [inv_smul_smul]
      exact iff_of_true (by simpa only [eq,ite_true] using hh) eq
    · rename_i ne
      rw [one_smul]
      exact iff_of_false (by simpa only [ite_eq_right ne] using hh) ne
  refine ⟨⟨fun i x => (go (c x i),(c x i).1),fun i =>
    hc.comp (fun f => (go (f i),(f i).1)),?_⟩⟩
  intro i j x y eq move
  change (c x i).1 = (c y j).1 at eq
  change go (c x i) • x = go (c y j) • y at move
  have hx := used x i
  rw [move,eq] at hx
  have he : c x i = c y j := Prod.ext eq (Bool.eq_iff_iff.mpr (hx.symm.trans (used y j)))
  rw [he] at move
  obtain rfl := smul_left_cancel _ move
  exact ⟨(c x).injective he,rfl⟩

end Paper8.Fiber.Selection
