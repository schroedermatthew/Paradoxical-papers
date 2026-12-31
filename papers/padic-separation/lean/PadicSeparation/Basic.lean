import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ENat.Lattice
import Mathlib.Tactic.Linarith

/-! # §1. Integer coefficient boxes, valuation at zero and the maximum -/
noncomputable section
open scoped Classical
open Finset
namespace PadicSeparation

abbrev Coeff (N : ℕ) := Fin (N+1) → ℤ
abbrev Box (N B : ℕ) := Fin (N+1) → Set.Icc (-(B : ℤ)) B

variable {p N B : ℕ} [hp : Fact p.Prime]

def raw (c : Box N B) : Coeff N := fun i => (c i).val

def bounded (B : ℕ) (c : Coeff N) := ∀ i, -(B : ℤ) ≤ c i ∧ c i ≤ B

theorem raw_bounded (c : Box N B) : bounded B (raw c) := fun i => (c i).prop

theorem card_box (N B : ℕ) : Fintype.card (Box N B) = (2*B+1)^(N+1) := by
  rw [Fintype.card_fun,Fintype.card_fin,← Set.toFinset_card,Set.toFinset_Icc,Int.card_Icc]
  congr 1
  omega

def value (x : ℤ_[p]) (c : Coeff N) := ∑ i, (c i : ℤ_[p]) * x ^ (i : ℕ)

theorem value_sub (x : ℤ_[p]) (c d : Coeff N) :
    value x (c-d) = value x c - value x d := by
  simp only [value,Pi.sub_apply,Int.cast_sub,sub_mul,sum_sub_distrib]

def ν (x : ℤ_[p]) : ℕ∞ := if x = 0 then ⊤ else (x.valuation : ℕ∞)

theorem digits (x : ℤ_[p]) (s : ℕ) : (s : ℕ∞) ≤ ν x ↔ PadicInt.toZModPow s x = 0 := by
  by_cases h : x = 0
  · simp [h,ν]
  rw [ν,ite_eq_right h,ENat.natCast_le_natCast,← RingHom.mem_ker,PadicInt.ker_toZModPow,
    PadicInt.mem_span_pow_iff_le_valuation _ h]

theorem le_ν (x : ℤ_[p]) (s : ℕ) : (s : ℕ∞) ≤ ν x ↔ (p : ℤ_[p])^s ∣ x := by
  rw [digits,← RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]

/-- The finite maximum, retaining infinity for an exact zero of a nonzero polynomial. -/
def maxVal (N B : ℕ) (x : ℤ_[p]) : ℕ∞ :=
  ⨆ c : Box N B, if raw c = 0 then 0 else ν (value x (raw c))

def V (a : ℝ) (N : ℕ) (x : ℤ_[p]) := maxVal N ⌊(N : ℝ)^a⌋₊ x

theorem le_maxVal {c : Coeff N} (hc : c ≠ 0) (hb : bounded B c) (x : ℤ_[p]) :
    ν (value x c) ≤ maxVal N B x := by
  let f : Box N B := fun i => ⟨c i,hb i⟩
  exact le_iSup_of_le f (by rw [show raw f = c from rfl,ite_eq_right hc])

theorem maxVal_le {x : ℤ_[p]} {s : ℕ∞} (h : ∀ c : Coeff N, c ≠ 0 → bounded B c →
    ν (value x c) ≤ s) : maxVal N B x ≤ s := by
  apply iSup_le
  intro c
  split
  · exact zero_le
  · exact h _ ‹_› (raw_bounded _)

theorem maxVal_lt {x : ℤ_[p]} {s : ℕ} (hb : 1 ≤ B) :
    maxVal N B x < s ↔ ∀ c : Coeff N, c ≠ 0 → bounded B c → PadicInt.toZModPow s (value x c) ≠ 0 := by
  constructor
  · intro h c hn bd
    exact mt (digits _ _).mpr (not_le.mpr (lt_of_le_of_lt (le_maxVal hn bd _) h))
  intro h
  cases s with
  | zero =>
    have ne : (fun _ : Fin (N+1) => (1 : ℤ)) ≠ 0 := fun e => one_ne_zero (congrFun e 0)
    exact (h _ ne (fun _ => by omega) ((digits _ 0).mp (by simp))).elim
  | succ s =>
    rw [Nat.cast_succ,ENat.lt_add_one_iff (by simp)]
    apply maxVal_le
    intro c hn bd
    have e := lt_of_not_ge (mt (digits _ _).mp (h c hn bd))
    rwa [Nat.cast_succ,ENat.lt_add_one_iff (by simp)] at e

end PadicSeparation
