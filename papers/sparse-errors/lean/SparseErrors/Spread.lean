import SparseErrors.Values

/-! # §§3.1 and 5.1. Spreading a unit uniformly over a prescribed finite set -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]


open Accounting

/-- At each recipient y the set R y covers all possible sources. Its size
times h must fit in each source's target set. Covers may overlap. -/
theorem uniform_transfer [MeasurableEq X] [MeasurableConstSMul G X]
    {C A : Set X} (mc : MeasurableSet C) (sub : C ⊆ A)
    (L : Finset G) (h : ℕ) (pos : 0 < h) (P R : X → Finset X)
    (mp : Measurable fun z : X × X => z.2 ∈ P z.1)
    (some : ∀ x ∈ C, (P x).Nonempty)
    (hit : ∀ x ∈ C, ∀ y ∈ P x, y ∈ A ∧ y ∈ L.image (· • x) ∧
      x ∈ R y ∧ h * (R y).card ≤ (P x).card) :
    ∃ m, BorelTransfer L C A h m := by
  let Q := fun x => if x ∈ C then P x else ∅
  have mem (x y) : y ∈ Q x ↔ x ∈ C ∧ y ∈ P x := by
    by_cases hx : x ∈ C <;> simp [Q,hx]
  have mq : Measurable fun z : X × X => z.2 ∈ Q z.1 := by
    simp only [mem]
    exact (mc.mem.comp measurable_fst).and mp
  have inc (x) : Q x ⊆ L.image (· • x) := by
    intro y e
    obtain ⟨hx,hy⟩ := (mem _ _).mp e
    exact (hit _ hx _ hy).2.1
  let w (x y) : ℝ := if y ∈ Q x then 1 else 0
  have reg : Good (Function.uncurry w) := Good.branch mq.setOf Good.one Good.zero
  have den (x) : ∑ y ∈ L.image (· • x), w x y = ((Q x).card : ℝ) := by
    rw [← Finset.sum_subset (inc x) (fun z _ hz => show w x z = 0 from ite_eq_right hz)]
    simp [w,Finset.sum_ite_mem]
  have gd : Good fun x => ((Q x).card : ℝ) := by
    simp_rw [← den]
    apply Good.sites measurable_id L w
    intro i
    exact reg.comp (measurable_id.prodMk (measurable_const_smul i))
  let m (x y) := w x y / (Q x).card
  have g : Good (Function.uncurry m) := reg.div (gd.comp measurable_fst)
  obtain ⟨S,s⟩ := g.finite
  have nz (x y) (e : m x y ≠ 0) : x ∈ C ∧ y ∈ P x := by
    apply (mem _ _).mp
    by_contra no
    simp [m,w,no] at e
  have nn (x y) : 0 ≤ m x y := div_nonneg (by unfold w; split <;> simp) (Nat.cast_nonneg _)
  refine ⟨m,⟨⟨pos,sub,nn,?_,?_,?_⟩,g.meas,S,fun x y => s (x,y)⟩⟩
  · intro x y e
    obtain ⟨a,b⟩ := nz x y e
    exact ⟨a,(hit _ a _ b).1,Finset.mem_image.mp ((hit _ a _ b).2.1)⟩
  · intro x
    unfold m
    rw [← Finset.sum_div,den]
    by_cases hx : x ∈ C
    · rw [ite_eq_left hx]
      exact div_self (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (by simpa [Q,hx] using some x hx)).ne')
    simp [Q,hx]
  intro y
  have base : (0 : ℝ) ≤ (if y ∈ A then 1 else 0) / h :=
    div_nonneg (by split <;> simp) (Nat.cast_nonneg _)
  by_cases hy : y ∈ A
  swap
  · exact (Finset.sum_eq_zero (fun x _ => show m x y = 0 from not_not.mp fun e =>
      hy (hit x (nz _ _ e).1 _ (nz _ _ e).2).1)).le.trans base
  rw [ite_eq_left hy]
  let Z := L.image (fun l => l⁻¹ • y)
  have bound (x) : m x y ≤ if x ∈ R y then 1 / ((h : ℝ) * (R y).card) else 0 := by
    by_cases e : m x y = 0
    · rw [e]
      split
      · exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      exact le_rfl
    obtain ⟨a,b⟩ := nz x y e
    obtain ⟨_,_,c,d⟩ := hit x a y b
    have v := Nat.cast_pos (α := ℝ) |>.mpr (Finset.card_pos.mpr (show (R y).Nonempty from ⟨x,c⟩))
    rw [ite_eq_left c]
    unfold m w
    rw [ite_eq_left ((mem _ _).mpr ⟨a,b⟩)]
    apply one_div_le_one_div_of_le (mul_pos (Nat.cast_pos.mpr pos) v)
    simp only [← Nat.cast_mul,Nat.cast_le,Q,ite_eq_left a]
    exact d
  calc
    _ ≤ ∑ x ∈ Z, if x ∈ R y then (1 : ℝ) / (h * ((R y).card : ℝ)) else 0 :=
      Finset.sum_le_sum fun _ _ => bound _
    _ = ((Z.filter (· ∈ R y)).card : ℝ) / (h * ((R y).card : ℝ)) := by
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
    _ ≤ ((R y).card : ℝ) / (h * ((R y).card : ℝ)) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
        (fun _ hx => (Finset.mem_filter.mp hx).2)))
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    _ ≤ _ := by
      by_cases e : (R y).card = 0
      · simp [e]
      rw [div_mul_eq_div_div_swap, div_self (Nat.cast_ne_zero.mpr e)]

end SparseErrors
