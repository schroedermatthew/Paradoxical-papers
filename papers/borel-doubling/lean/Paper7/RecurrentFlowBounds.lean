import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Paper7.RecurrentFlow

/-! # Paper 7, §6.4. Finite support and both height cutoffs -/

noncomputable section
open Function Set Classical
namespace Paper7.Recurrent

structure FreeScores (n k : ℕ) where
  F : Slot → ℤ → Z n → ℤ
  R : ℕ
  M : ℤ
  support : Finset Slot
  borel : ∀ a q, Measurable (F a q)
  pos : 0 < M
  bound : ∀ a q x, |F a q x| < M
  off : ∀ a ∉ support, ∀ q x, F a q x = 0
  low : ∀ a q x, q < -(R : ℤ) → F a q x = 0
  high : ∀ a q x, (R : ℤ) ≤ q → F a q x = F a R x
  flip : ∀ a q x, F (rev a) q (moveTo a x) = -F a (q - rise a x) x
  balance : ∀ (s : Finset Slot), support ⊆ s → ∀ t (x : Z n), x ∈ freePart n →
    -(∑ a ∈ s, F a (t - rise a x) x) ≤ Threshold.cutoff k R t

namespace Walk
variable {n : ℕ}

def used : Word → Finset Slot
  | [] => ∅
  | a::w => insert a (insert (rev a) (used w))

theorem covers_used (w : Word) : Covers (used w) w := by
  induction w with
  | nil => simp [Covers]
  | cons a w ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl|h
    · simp [used]
    · obtain ⟨u,v⟩ := ih c h
      simp [used,u,v]

theorem outside (w : Word) (f : Z n → ℤ) (c : Slot) (t : ℤ) (x : Z n)
    (hc : c ∉ used w) : field w f c t x = 0 := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
    simp only [used,Finset.mem_insert,not_or] at hc
    simp only [field,hc.1,hc.2.1,ite_false,ih _ hc.2.2,sub_zero,add_zero]

theorem measurable_base (w : Word) {f : Z n → ℤ} (hf : Measurable f)
    (t : Z n → ℤ) (mt : Measurable t) :
    Measurable (fun x => base w f (t x) x) :=
  Measurable.ite (measurableSet_le (cont_height w).measurable mt) hf measurable_const

theorem measurable_field (w : Word) {f : Z n → ℤ} (hf : Measurable f)
    (c : Slot) (t : Z n → ℤ) (mt : Measurable t) :
    Measurable (fun x => field w f c (t x) x) := by
  induction w generalizing f with
  | nil => exact measurable_const
  | cons a w ih =>
    have h : Measurable (push a f) := hf.comp (continuous_moveTo _).measurable
    exact ((Measurable.ite (MeasurableSet.const _) (measurable_base (a::w) hf t mt)
      measurable_const).sub (Measurable.ite (MeasurableSet.const _)
        (measurable_base w h t mt) measurable_const)).add (ih h)

theorem field_bound (w : Word) (f : Z n → ℤ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (c : Slot) (t : ℤ) (x : Z n) :
    |field w f c t x| ≤ (w.length : ℤ) := by
  induction w generalizing f with
  | nil => simp [field]
  | cons a w ih =>
    have h := ih (push a f) (fun z => hf _)
    have e := hf x
    have u : 0 ≤ push a f x ∧ push a f x ≤ 1 := hf _
    rw [field,abs_le,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [abs_le] at h
    unfold base
    split_ifs <;> omega

theorem field_low (w : Word) (f : Z n → ℤ) (c : Slot) (t : ℤ) (x : Z n)
    (ht : t < -(budget n w : ℤ)) : field w f c t x = 0 := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
    have u := abs_le.mp (bounds w x)
    have v := abs_le.mp (bounds (a::w) x)
    have le : (budget n w : ℤ) ≤ budget n (a::w) := by simp [budget]
    rw [field,ih _ (by omega)]
    simp only [base,ite_eq_right (show ¬height (a::w) x ≤ t by omega),
      ite_eq_right (show ¬height w x ≤ t by omega),ite_self,sub_zero,add_zero]

theorem field_high (w : Word) (f : Z n → ℤ) (c : Slot) (t r : ℤ) (x : Z n)
    (ht : (budget n w : ℤ) ≤ t) (hr : (budget n w : ℤ) ≤ r) :
    field w f c t x = field w f c r x := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
    have u := abs_le.mp (bounds w x)
    have v := abs_le.mp (bounds (a::w) x)
    have le : (budget n w : ℤ) ≤ budget n (a::w) := by simp [budget]
    rw [field,field,ih _ (by omega) (by omega)]
    simp only [base,ite_eq_left (v.2.trans ht),ite_eq_left (v.2.trans hr),
      ite_eq_left (u.2.trans (le.trans ht)),ite_eq_left (u.2.trans (le.trans hr))]

end Walk
end Paper7.Recurrent
