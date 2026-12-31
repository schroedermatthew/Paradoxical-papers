import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Section 5. Detecting starts and ends in the binary lamp array.
Block n here has endpoints A n and B (n+1). -/

noncomputable section
open Filter Set
open scoped Classical

namespace LampSpeed.Binary

structure Blocks (X : Type) where
  A : ℕ → X → ℤ
  B : ℕ → X → ℤ
  origin : ∀ x, B 0 x = 0
  start : ∀ n x, B n x + 1 ≤ A n x
  finish : ∀ n x, A n x + 1 ≤ B (n+1) x

namespace Blocks

variable {X : Type} (u : Blocks X)

def mark (x : X) (i : ℤ) : Prop :=
  ∃ n, i = u.A n x ∨ i = u.B (n+1) x

def bit (x : X) (i : ℤ) : ZMod 2 := if u.mark x i then 1 else 0

lemma measurable_bit [MeasurableSpace X] (ha : ∀ n, Measurable (u.A n))
    (hb : ∀ n, Measurable (u.B n)) (i : ℤ) : Measurable (fun x => u.bit x i) := by
  apply Measurable.ite _ measurable_const measurable_const
  simp only [mark, ofPred_exists]
  exact MeasurableSet.iUnion fun n =>
    (measurableSet_eq_fun measurable_const (ha n)).union
      (measurableSet_eq_fun measurable_const (hb (n+1)))

lemma mono (x : X) : Monotone fun n => u.B n x :=
  monotone_nat_of_le_succ fun n => by
    have := u.start n x
    have := u.finish n x
    omega

lemma bounds {x : X} {i : ℤ} {n : ℕ}
    (h : i = u.A n x ∨ i = u.B (n+1) x) :
    u.A n x ≤ i ∧ i ≤ u.B (n+1) x := by
  have := u.finish n x
  omega

lemma first_start {n : ℕ} {x : X} {i : ℤ} (hi : u.B n x < i) (h : u.mark x i) :
    u.A n x ≤ i := by
  obtain ⟨m,hm⟩ := h
  have := u.bounds hm
  rcases lt_trichotomy m n with hmn|rfl|hnm
  · have hb : u.B (m+1) x ≤ u.B n x := u.mono x hmn
    omega
  · exact this.1
  · have hb : u.B (n+1) x ≤ u.B m x := u.mono x hnm
    have := u.start m x
    have := u.finish n x
    omega

lemma first_end {n : ℕ} {x : X} {i : ℤ} (hi : u.A n x < i) (h : u.mark x i) :
    u.B (n+1) x ≤ i := by
  obtain ⟨m,hm⟩ := h
  have := u.bounds hm
  rcases lt_trichotomy m n with hmn|rfl|hnm
  · have hb : u.B (m+1) x ≤ u.B n x := u.mono x hmn
    have := u.start n x
    omega
  · omega
  · have hb : u.B (n+1) x ≤ u.B m x := u.mono x hnm
    have := u.start m x
    omega

theorem recover {x y : X} (h : ∀ i, u.bit x i = u.bit y i) (n : ℕ) :
    u.B n x = u.B n y ∧ u.A n x = u.A n y := by
  have hm (i : ℤ) : u.mark x i ↔ u.mark y i := by
    have hi := h i
    by_cases hx : u.mark x i <;> by_cases hy : u.mark y i <;> simp [bit,hx,hy] at hi ⊢
  have a {m : ℕ} (e : u.B m x = u.B m y) : u.A m x = u.A m y := by
    have := u.start m x
    have := u.start m y
    exact le_antisymm
      (u.first_start (by omega) ((hm _).mpr ⟨m, Or.inl rfl⟩))
      (u.first_start (by omega) ((hm _).mp ⟨m, Or.inl rfl⟩))
  induction n with
  | zero =>
    have e := (u.origin x).trans (u.origin y).symm
    exact ⟨e, a e⟩
  | succ n ih =>
    have := u.finish n x
    have := u.finish n y
    have e : u.B (n+1) x = u.B (n+1) y := le_antisymm
      (u.first_end (by omega) ((hm _).mpr ⟨n, Or.inr rfl⟩))
      (u.first_end (by omega) ((hm _).mp ⟨n, Or.inr rfl⟩))
    exact ⟨e, a e⟩

/-- Translating sufficiently late blocks leaves finitely many mismatched bits. -/
theorem finite_diff {x y : X} {h : ℤ}
    (ht : ∀ᶠ n in atTop, u.A n y = u.A n x + h ∧ u.B (n+1) y = u.B (n+1) x + h) :
    (Function.support (fun i => u.bit y i - u.bit x (i-h))).Finite := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ht
  apply (finite_Icc (min 0 h) (max (u.B N y) (u.B N x + h))).subset
  intro i hi
  change u.bit y i - u.bit x (i-h) ≠ 0 at hi
  by_cases hy : u.mark y i
  · have hx : ¬u.mark x (i-h) := fun hx => by simp [bit, hx, hy] at hi
    obtain ⟨m,hm⟩ := hy
    by_cases hmN : N ≤ m
    · have := hN m hmN
      exact False.elim (hx ⟨m,by omega⟩)
    have := u.bounds hm
    have := u.start m y
    have hb : u.B 0 y ≤ u.B m y := u.mono y (Nat.zero_le _)
    have hu : u.B (m+1) y ≤ u.B N y := u.mono y (by omega)
    have := u.origin y
    rw [mem_Icc]
    omega
  · have hx : u.mark x (i-h) := by
      by_contra hx
      simp [bit, hx, hy] at hi
    obtain ⟨m,hm⟩ := hx
    by_cases hmN : N ≤ m
    · have := hN m hmN
      exact False.elim (hy ⟨m,by omega⟩)
    have := u.bounds hm
    have := u.start m x
    have hb : u.B 0 x ≤ u.B m x := u.mono x (Nat.zero_le _)
    have hu : u.B (m+1) x ≤ u.B N x := u.mono x (by omega)
    have := u.origin x
    rw [mem_Icc]
    omega

end Blocks
end LampSpeed.Binary
