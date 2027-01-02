import FOne.Base
import Mathlib.Data.Fintype.BigOperators

/-! # Counting the rejected tuples in one extension step

At a fixed point in one column, the predicate saying that the radius-`t`
ball contains an old assignment is monotone in `t`. Only one threshold
can straddle its transition. A second source of rejection is a menu
index which fails to pad the point. The choices in different columns are
independent coordinates of a finite alphabet.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset FOne

namespace Weiss.Extension

variable {n Q C m k b : ℕ}

abbrev Ticket (n : ℕ) := Fin 4 × Fin n

/-- A ticket permits copying from the inner ball or using a good menu
index when even the outer ball has no old assignment. -/
def accepts (near : ℕ → Prop) (bad : Fin n → Prop) (a : Ticket n) : Prop :=
  near a.1.val ∨ (¬ near (a.1.val + 1) ∧ ¬ bad a.2)

/-- In a single column at most half of all tickets fail. -/
theorem ticket_bound {near : ℕ → Prop} (hmono : Monotone near)
    {bad : Fin n → Prop} (hbad : 4 * (univ.filter bad).card ≤ n) :
    2 * (univ.filter fun a => ¬ accepts near bad a).card ≤ Fintype.card (Ticket n) := by
  let L := univ.filter fun t : Fin 4 => ¬ near t.val ∧ near (t.val + 1)
  have hL : L.card ≤ 1 := by
    refine card_le_one.mpr fun s hs t ht => ?_
    obtain ⟨hs₁, hs₂⟩ := (mem_filter.mp hs).2
    obtain ⟨ht₁, ht₂⟩ := (mem_filter.mp ht).2
    rcases lt_trichotomy s.val t.val with h | h | h
    · exact (ht₁ (hmono (show s.val + 1 ≤ t.val from h) hs₂)).elim
    · exact Fin.ext h
    · exact (hs₁ (hmono (show t.val + 1 ≤ s.val from h) ht₂)).elim
  have sub : (univ.filter fun a => ¬ accepts near bad a) ⊆
      (L ×ˢ univ) ∪ (univ ×ˢ univ.filter bad) := by
    intro a ha
    have h := (mem_filter.mp ha).2
    by_cases hb : bad a.2
    · exact mem_union_right _ (mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hb⟩⟩)
    · have hl : a.1 ∈ L := mem_filter.mpr ⟨mem_univ _, fun hn => h (.inl hn),
        by_contra fun hn => h (.inr ⟨hn, hb⟩)⟩
      exact mem_union_left _ (mem_product.mpr ⟨hl, mem_univ _⟩)
  refine (Nat.mul_le_mul_left 2 ((card_le_card sub).trans (card_union_le _ _))).trans ?_
  simp only [card_product, card_fin, Ticket, Fintype.card_prod, Fintype.card_fin]
  have ht : L.card * n ≤ n := (Nat.mul_le_mul_right n hL).trans_eq (one_mul n)
  omega

/-- Every column must reject for the whole tuple to fail. -/
theorem tuple_bound {D : Type} [Fintype D] (P : Fin C → D → Prop)
    (h : ∀ c, 2 * (univ.filter fun a => ¬ P c a).card ≤ Fintype.card D) :
    2 ^ C * (univ.filter fun u : Fin C → D => ¬ ∃ c, P c (u c)).card ≤
      Fintype.card (Fin C → D) := by
  let L (c : Fin C) := univ.filter fun a => ¬ P c a
  have he : (univ.filter fun u : Fin C → D => ¬ ∃ c, P c (u c)) =
      Fintype.piFinset L := by
    ext u
    simp [L, Fintype.mem_piFinset]
  rw [he, Fintype.card_piFinset, Fintype.card_fun, Fintype.card_fin]
  calc
    _ = ∏ c, 2 * (L c).card := by rw [prod_mul_distrib]; simp
    _ ≤ ∏ _c : Fin C, Fintype.card D := prod_le_prod' fun c _ => h c
    _ = _ := by simp

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

private theorem coverage (P : Ω → Prop)
    (h : 2 ^ C * (univ.filter fun u => ¬ P u).card ≤ Fintype.card Ω) :
    (1 : ℝ) ≤ ((univ.filter P).card : ℝ) / Fintype.card Ω + 1 / 2 ^ C := by
  have hpos : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  calc
    (1 : ℝ) = ((univ.filter P).card : ℝ) / Fintype.card Ω +
        ((univ.filter fun u => ¬ P u).card : ℝ) / Fintype.card Ω := by
      rw [← add_div, ← Nat.cast_add, card_filter_add_card_filter_not, card_univ, div_self hpos.ne']
    _ ≤ _ := by
      refine add_le_add le_rfl ?_
      rw [div_le_div_iff₀ hpos (by positivity), one_mul, mul_comm]
      exact_mod_cast h

/-- Subtract the rows actually selected by `ManyPick` from the old
vacancies. The only losses are tuple rejection and selection error. -/
theorem remaining_bound (V B : Fin Q → Prop) (P : Fin Q → Ω → Prop)
    (hv : (univ.filter V).card ≤ m) (hB : ∀ i, B i → V i)
    (hP : ∀ i, V i → 2 ^ C * (univ.filter fun u => ¬ P i u).card ≤ Fintype.card Ω)
    (hpick : (∑ i, ((univ.filter (P i)).card : ℝ) / Fintype.card Ω) ≤
      (∑ i, ind (B i)) + (m : ℝ) / k)
    (hb : (m : ℝ) / 2 ^ C + (m : ℝ) / k ≤ (b : ℝ)) :
    (univ.filter fun i => V i ∧ ¬ B i).card ≤ b := by
  have step (i : Fin Q) :
      ind (V i ∧ ¬ B i) + ind (B i) ≤
        ((univ.filter (P i)).card : ℝ) / Fintype.card Ω + ind (V i) * (1 / 2 ^ C) := by
    by_cases hi : V i
    · by_cases h : B i <;> simpa [ind, hi, h] using coverage (P i) (hP i hi)
    · have hn := mt (hB i) hi
      simp only [ind, hi, hn, false_and, if_false, zero_mul, add_zero]
      positivity
  have h := sum_le_sum (s := univ) fun i _ => step i
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, mul_one_div] at h
  have count (W : Fin Q → Prop) [DecidablePred W] :
      (∑ i, ind (W i)) = ((univ.filter W).card : ℝ) := by
    rw [← sum_boole]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : W i <;> simp [ind, hi]
  have he : (∑ i, ind (V i)) / 2 ^ C ≤ (m : ℝ) / 2 ^ C := by
    rw [count]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hv) (by positivity)
  have hr : (∑ i, ind (V i ∧ ¬ B i)) ≤ (b : ℝ) := by
    linarith only [h, he, hpick, hb]
  rw [count] at hr
  exact Nat.cast_le.mp hr

end Weiss.Extension
