import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max

/-! # §6.1. Overlapping windows, gaps and the sharp interval count -/

open Finset
open scoped Classical
noncomputable section
namespace LampDimension

def Good (s : ℕ) (f : ℤ → ℤ) (x : ℤ) :=
  ∀ r : ℤ, -(s : ℤ) ≤ r → r ≤ s → f (x+r) = f x + r

def InRange (P : ℕ) {X : Type} (f : X → ℤ) :=
  ∀ x, 0 ≤ f x ∧ f x < P

def safe (s P : ℕ) := Ico (s : ℤ) ((P : ℤ)-s)

theorem safe_card (s P : ℕ) : (safe s P).card = P - 2*s := by
  rw [safe,Int.card_Ico]
  omega

variable {s P : ℕ} {f : ℤ → ℤ} {x y : ℤ}

theorem Good.safe (h : Good s f x) (b : InRange P f) : f x ∈ safe s P := by
  have a := h (-s) le_rfl (by omega)
  have c := h s (by omega) le_rfl
  have d := b (x + -s)
  have e := b (x + s)
  rw [LampDimension.safe,mem_Ico]
  omega

/-- The point x+s lies in both windows when their centers are at most 2s apart. -/
theorem Good.overlap (a : Good s f x) (b : Good s f y)
    (l : x ≤ y) (d : y ≤ x + 2*s) : f x - x = f y - y := by
  have h := a s (by omega) le_rfl
  have k := b (x+s-y) (by omega) (by omega)
  rw [show y + (x+s-y) = x+s by omega] at k
  omega

theorem Good.between (a : Good s f x) (b : Good s f y)
    {z : ℤ} (l : x ≤ z) (u : z ≤ y) (d : y ≤ x + 2*s) : Good s f z := by
  have e := a.overlap b (l.trans u) d
  have window (w : ℤ) (lw : x-s ≤ w) (uw : w ≤ y+s) : f w - w = f x - x := by
    by_cases h : w ≤ x + s
    · have g := a (w-x) (by omega) (by omega)
      rw [show x + (w-x) = w by omega] at g
      omega
    · have g := b (w-y) (by omega) (by omega)
      rw [show y + (w-y) = w by omega] at g
      omega
  intro r lr ur
  have h := window z (by omega) (by omega)
  have k := window (z+r) (by omega) (by omega)
  omega

def slots (s P : ℕ) (f : ℤ → ℤ) (x : ℤ) : Finset ℕ :=
  (range P).filter fun k => Good s f (x+k)

/-- In an interval either all good positions share one offset, or the
first different offset is preceded by a full gap of 2s bad positions. -/
theorem interval_count (b : InRange P f) (x : ℤ) (s : ℕ) :
    (slots s P f x).card ≤ P - 2*s := by
  let T := slots s P f x
  have part : T ⊆ range P := filter_subset _ _
  have good (k : ℕ) (hk : k ∈ T) := (mem_filter.mp hk).2
  by_cases a : T.Nonempty
  · let i := T.min' a
    have hi : i ∈ T := T.min'_mem a
    let c (k : ℕ) := f (x+k) - (x+k)
    let U := T.filter fun j => c j ≠ c i
    by_cases h : U.Nonempty
    · let j := U.min' h
      obtain ⟨hj,ne⟩ := mem_filter.mp (show j ∈ U from U.min'_mem h)
      have ji : i ≤ j := T.min'_le _ hj
      have sep : i + 2*s < j := by
        by_contra! e
        exact ne ((Good.overlap (good _ hi) (good _ hj) (by omega) (by omega)).symm)
      have gap : Ico (j-2*s) j ⊆ range P \ T := by
        intro k hk
        obtain ⟨kl,ku⟩ := mem_Ico.mp hk
        refine mem_sdiff.mpr ⟨mem_range.mpr (ku.trans (mem_range.mp (part hj))),?_⟩
        intro hkt
        have eq : c k = c j := Good.overlap (good _ hkt) (good _ hj) (by omega) (by omega)
        have member : k ∈ U := mem_filter.mpr ⟨hkt,by rwa [eq]⟩
        exact ku.not_ge (U.min'_le _ member)
      have count := card_le_card gap
      rw [Nat.card_Ico,card_sdiff_of_subset part,card_range] at count
      change T.card ≤ _
      have lt : j < P := mem_range.mp (part hj)
      have valid := card_le_card part
      rw [card_range] at valid
      omega
    · have eq (k) (hk : k ∈ T) : c k = c i :=
        by by_contra ne; exact h ⟨k, mem_filter.mpr ⟨hk,ne⟩⟩
      rw [← safe_card]
      refine card_le_card_of_injOn (fun k : ℕ => f (x+k))
        (fun k hk => Good.safe (good k hk) b) ?_
      intro k hk l hl e
      have g := (eq k hk).trans (eq l hl).symm
      unfold c at g
      change f (x+k) = f (x+l) at e
      omega
  · change T.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp a,card_empty]
    exact Nat.zero_le _

end LampDimension
