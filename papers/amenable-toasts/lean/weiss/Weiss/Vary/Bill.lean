import Weiss.Vary.Cost

/-! # Row estimates on the graph retained for a name -/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset Real
open FOne (Vec Skew Cell)

namespace Weiss.Vary

variable {V : Type*} {m L : ℕ} {P : ℝ} {N : V → Finset V} {ext : V → Vec L}
  {bd : V → Prop} {A : V → Chart m L} {u r : V → Vec L} {a : V → V → Vec L}

theorem thin_cell (h : Cell P N ext bd) (A : V → Chart m L) (i : Fin L) :
    Cell P (thin N A i) ext bd where
  refl x := mem_filter.mpr ⟨h.refl x, Iff.rfl⟩
  symm x y hy := by
    obtain ⟨hy, hi⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨h.symm x y hy, hi.symm⟩
  degree x := (Nat.cast_le.mpr (card_filter_le _ _)).trans (h.degree x)
  nonneg := h.nonneg
  inside := h.inside

theorem kernel_nonneg (P : ℝ) (N : V → Finset V) (A : V → Chart m L)
    (u r : V → Vec L) (a : V → V → Vec L) (x y : V) (i : Fin L) :
    0 ≤ kernel P N A u r a x y i := by
  unfold kernel
  split
  · exact FOne.kernel_nonneg ..
  · exact le_rfl

theorem bill_nonneg (h : Cell P N ext bd) (hp : 0 < P) (ha : Skew a)
    (A : V → Chart m L) (u r : V → Vec L) (x : V) (i : Fin L) :
    0 ≤ bill P N ext A u r a x i := by
  unfold bill
  split
  · exact (thin_cell h A i).bill_nonneg hp ha u r x i
  · exact le_rfl

theorem bill_ge (h : Cell P N ext bd) (hp : 0 < P) (A : V → Chart m L)
    (u r : V → Vec L) (a : V → V → Vec L) {x y : V} {i : Fin L}
    (hi : i ∈ (A x).live) (hy : y ∈ thin N A i x) :
    (u x i - u y i)^2 + a x y i ≤ bill P N ext A u r a x i := by
  rw [bill, if_pos hi]
  exact (thin_cell h A i).bill_ge hp u r a hy i

theorem bill_le_cost (h : Cell P N ext bd) (hp : 0 < P) (ha : Skew a) (n : ℕ)
    (A : V → Chart m L) (u r : V → Vec L) (x : V) (i : Fin L) :
    bill P N ext A u r a x i ≤ cost n P N ext A u r a x :=
  le_add_of_nonneg_of_le (heat_nonneg ..)
    (single_le_sum (f := bill P N ext A u r a x) (fun _ _ => bill_nonneg h hp ha A u r x _)
      (mem_univ _))

theorem r_le (h : Cell P N ext bd) (hp : 0 < P) (A : V → Chart m L) (u r : V → Vec L)
    (a : V → V → Vec L) (x : V) (i : Fin L) (hi : i ∈ (A x).live) :
    r x i ≤ bill P N ext A u r a x i := by
  rw [bill, if_pos hi]
  exact (thin_cell h A i).r_le hp u r a x i

end Weiss.Vary
