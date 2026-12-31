import Paper7.FineCutArrayFlow

/-! # Paper 7 §§11.1 and 13.1. Net inward flow on the entire array space

An injection and a Borel choice of its short words give exactly one
departure per array, at most one arrival and hence the sharp cutoff
budget. Reflection at unused colors requires only a fixed shifted array.
-/

noncomputable section
open Paper7.Threshold Paper7.Barrier Function Classical
open Paper7.Arrays.Example (Γ T step_mul_self)
namespace Paper7.TreeGame.Fine.Array
variable {n r : ℕ} {f : T n → T n} (s : Choice n r f)

def source (a : Word n r) (y : T n) : ℤ := if s.w y = a then 1 else 0

theorem bit (a : Word n r) (y : T n) : 0 ≤ source s a y ∧ source s a y ≤ 1 := by
  unfold source
  split <;> omega

def net : Current n := fun t i y => ∑ a, flow a.val.reverse (source s a) t i y
def arrivals (y : T n) := ∑ a, ends a.val.reverse (source s a) y
def kept (t : ℤ) (y : T n) := ∑ a, starts a.val.reverse (source s a) t y

theorem undo (w : List (Palette n)) (x : T n) :
    (w.map generator).prod • ((w.reverse.map generator).prod • x) = x := by
  induction w generalizing x with
  | nil => simp
  | cons i w ih =>
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_append,List.prod_nil,mul_one,mul_smul]
    rw [ih]
    exact twice i x

theorem end_at (y : T n) (a : Word n r)
    (ha : s.w ((a.val.reverse.map generator).prod • y) = a) :
    f ((a.val.reverse.map generator).prod • y) = y := by
  rw [← s.move,ha,undo]

theorem arrival_count (hi : Injective f) (y : T n) :
    arrivals s y = if y ∈ Set.range f then 1 else 0 := by
  let A := Finset.univ.filter fun a : Word n r => s.w ((a.val.reverse.map generator).prod • y) = a
  have le : A.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have h := (Finset.mem_filter.mp ha).2
    have k := (Finset.mem_filter.mp hb).2
    have e := hi ((end_at s y a h).trans (end_at s y b k).symm)
    exact h.symm.trans ((congrArg s.w e).trans k)
  have eq : arrivals s y = (A.card : ℤ) := by
    simp only [arrivals,ends,source,Finset.sum_boole,A]
  rw [eq]
  split
  · rename_i h
    obtain ⟨x,hx⟩ := h
    have e : (((s.w x).val.reverse.map generator).prod • y) = x := by
      apply MulAction.injective (((s.w x).val.map generator).prod)
      exact (undo (s.w x).val y).trans ((s.move x).trans hx).symm
    have pos : 0 < A.card := Finset.card_pos.mpr
      ⟨s.w x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg s.w e⟩⟩
    omega
  · rename_i h
    have em : A = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro a ha
      exact h ⟨_,end_at s y a (Finset.mem_filter.mp ha).2⟩
    simp [em]

theorem kept_nonneg (t : ℤ) (y : T n) : 0 ≤ kept s t y := by
  apply Finset.sum_nonneg
  intro a _
  unfold starts
  split
  · exact (bit _ _ _).1
  · exact le_rfl

theorem kept_all {t : ℤ} (ht : (r:ℤ) ≤ t) (y : T n) : kept s t y = 1 := by
  have eq : kept s t y = ∑ a, source s a y := by
    apply Finset.sum_congr rfl
    intro a _
    exact starts_all (by rw [List.length_reverse]; have := a.property; omega) _ _
  rw [eq]
  simp [source]

theorem equation (t : ℤ) (y : T n) :
    ∑ i, net s t i y = (if 0 ≤ t then arrivals s y else 0) - kept s t y := by
  unfold net
  rw [Finset.sum_comm]
  simp only [total,Finset.sum_sub_distrib,arrivals,kept]
  by_cases h : 0 ≤ t <;> simp [h]

theorem full (hi : Injective f) {t : ℤ} (ht : (r:ℤ) ≤ t) (y : T n) :
    ∑ i, net s t i y = -(if y ∈ Set.range f then 0 else 1) := by
  rw [equation,ite_eq_left (by omega),arrival_count s hi,kept_all s ht]
  split <;> omega

theorem inward (hi : Injective f) (t : ℤ) (y : T n) :
    ∑ i, net s t i y ≤ budget r t := by
  by_cases h : (r:ℤ) ≤ t
  · rw [full s hi h,budget]
    split_ifs <;> omega
  rw [equation,arrival_count s hi,budget]
  have := kept_nonneg s t y
  split_ifs <;> omega

theorem reverse_net (t : ℤ) (i : Palette n) (y : T n) :
    net s (t-changeAt i y) i (shift i y) = -net s t i y := by
  simp only [net,reverse_flow,Finset.sum_neg_distrib]

theorem reflection (t : ℤ) (i : Palette n) (y : T n) (fix : shift i y = y) :
    net s t i y = 0 := by
  have h := flip i y
  rw [fix] at h
  have e := reverse_net s t i y
  rw [fix,show changeAt i y = 0 by omega,sub_zero] at e
  omega

theorem low {t : ℤ} (ht : t < -(r : ℤ)) (c : Palette n) (y : T n) :
    net s t c y = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  have := a.property
  rw [flow_low _ _ t (by rw [List.length_reverse]; omega)]
  rfl

theorem high {t : ℤ} (ht : r ≤ t) (c : Palette n) (y : T n) :
    net s t c y = net s r c y := by
  apply Finset.sum_congr rfl
  intro a _
  have h : (a.val.reverse.length : ℤ) ≤ r := by rw [List.length_reverse]; exact_mod_cast a.property
  rw [flow_high _ _ t r (h.trans ht) h]

def bound (n r : ℕ) : ℤ := ∑ a : Word n r, (a.val.reverse.length : ℤ)

theorem bounded (t : ℤ) (i : Palette n) (y : T n) :
    -bound n r ≤ net s t i y ∧ net s t i y ≤ bound n r := by
  unfold bound net
  rw [← Finset.sum_neg_distrib]
  exact ⟨Finset.sum_le_sum fun a _ => (flow_bound _ _ (bit s a) t i y).1,
    Finset.sum_le_sum fun a _ => (flow_bound _ _ (bit s a) t i y).2⟩

theorem measurable_net (t : ℤ) (i : Palette n) : Measurable (net s t i) := by
  have hm (a) : Measurable (source s a) :=
    measurable_const.ite (s.borel a) measurable_const
  suffices h : ∀ u : Finset (Word n r),
      Measurable (fun y => ∑ a ∈ u, flow a.val.reverse (source s a) t i y) from h Finset.univ
  intro u
  induction u using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    simp only [Finset.sum_insert ha]
    exact (measurable_flow _ (hm a) t i).add ih

end Paper7.TreeGame.Fine.Array
