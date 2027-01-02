import Weiss.Vary.Stability
import Weiss.Vary.PenaltyBounds
import Weiss.Vary.Directional
import Weiss.Vary.Compact
import Weiss.Vary.Variation
import Weiss.Vary.RowDeriv

/-! # Finite improvement on every cell -/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset Real
open FOne (Vec Scale tol trigger Cell)

namespace Weiss.Vary

theorem Optimal.full_time {V : Type*} [Fintype V] {n m L b : ℕ} {P s t : ℝ}
    {N : V → Finset V} {ext : V → Vec L} {bd : V → Prop}
    {A : V → Chart m L} {u r : V → Vec L} {a : V → V → Vec L} {d : V → ℝ}
    (op : Optimal n P N ext bd A b d s t u r a)
    (h : Scale n m P) (hc : Cell P N ext bd)
    (hu : ∀ x i, 0 ≤ u x i ∧ u x i ≤ Real.pi)
    (hs : 0 < s) (hsize : s * ((b : ℝ) + 1) ≤ (m : ℝ) / (100 * P))
    (hlevy : 4 ≤ b * tol P) (hd : ∀ x, trigger P m ≤ d x) (hd' : ∀ x, d x ≤ P * m)
    (hpen : penalty n P N ext bd A b d s t u r a ≤ 0) : t = s := by
  refine op.time.2.eq_or_lt.resolve_right ?_
  intro ht
  let w := weight n P N ext bd A b d t u r a
  let Q := law P N A u r a w
  have fo : FirstOrder n bd A u w Q :=
    fun j f l hf hl => (op.variation h.pos j f l hf hl).1
  have hn : ∀ x, 0 ≤ w x := fun _ => weight_nonneg _
  have crit : Critical n P N ext bd A u r a w := {
    cell := hc
    skew := op.skew
    box := fun x i => FOne.real_pi_box _ (hu x i)
    nn := hn
    high := positive_cost h op.time hsize hd
    bound := upper_cost h hs op.time hsize hd' hpen
    small := FOne.weighted_boundary h hs hlevy w hn (op.weighted_time ht)
    row := op.weighted_row h.pos
    sym := fo.sym
    grad := fo.grad
    stable := fun j f l hf hl => (op.variation h.pos j f l hf hl).2
  }
  exact crit.impossible h

universe v

/-- An unconditional step on an arbitrary finite cell, with a fixed charge
at the boundary. The charge is independent of the cell cardinality. -/
theorem cell_step {n m L b : ℕ} {P : ℝ} (h : Scale n m P) (hb : 4 ≤ b * tol P) :
    CellStep.{v} n m L P b := by
  intro V _ N ext bd A u r a s hc ha hu hcost hs hsize
  let d (x : V) := max (cost n P N ext A u r a x) (trigger P m)
  have hd : ∀ x, cost n P N ext A u r a x ≤ d x := fun _ => le_max_left _ _
  have hd₁ : ∀ x, trigger P m ≤ d x := fun _ => le_max_right _ _
  have hd₂ : ∀ x, d x ≤ P * m := by
    intro x
    refine max_le (hcost x) ?_
    have he := div_le_self h.mpos.le (show 1 ≤ 4*P by linarith [h.one])
    exact he.trans (le_mul_of_one_le_left h.mpos.le h.one)
  obtain ⟨t, u', r', a', op, hfix, hbox, hpen⟩ :=
    penalty_min (b := b) hs h.pos hc ha hu hd
  have heq := op.full_time h hc hbox hs hsize hb hd₁ hd₂ hpen
  subst t
  exact ⟨u', r', a', op.skew, hbox, hfix, penalty_cap hs le_rfl hpen⟩

theorem has_cell_step {n m : ℕ} (L : ℕ) {P : ℝ} (h : Scale n m P) :
    ∃ b : ℕ, CellStep.{v} n m L P b := by
  have hp := h.pos
  have ht : 0 < tol P := by unfold tol; positivity
  obtain ⟨b, hb⟩ := exists_nat_ge (4 / tol P)
  exact ⟨b, cell_step h ((div_le_iff₀ ht).mp hb)⟩

end Weiss.Vary
