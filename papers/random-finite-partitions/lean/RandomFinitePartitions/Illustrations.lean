import Mathlib.Probability.BorelCantelli
import Mathlib.Analysis.PSeries

/-! §§1 and 4. The auxiliary examples and the comparison of error rates. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
namespace RandomFinitePartitions

theorem origin_fiber {X : Type*} [Infinite X] (o : X) (s : X → X)
    (h : ∀ x, s x ∈ ({o} : Set X)) : {x | s x = s o}.Infinite := by
  have eq : ∀ x, s x = o := h
  simpa [eq] using (Set.infinite_univ : (Set.univ : Set X).Infinite)

/-- Consecutive intervals of length L with starts at distance at most one. -/
theorem adjacent_copies (a b L : ℕ) (h : a ≤ b+1) (k : b ≤ a+1) :
    L-1 ≤ ((Finset.Ico a (a+L)) ∩ (Finset.Ico b (b+L))).card := by
  have sub : Finset.Ico (max a b) (min a b + L) ⊆
      (Finset.Ico a (a+L)) ∩ (Finset.Ico b (b+L)) := by
    intro x hx
    simp only [Finset.mem_inter,Finset.mem_Ico] at *
    omega
  apply le_trans _ (Finset.card_le_card sub)
  rw [Nat.card_Ico]
  omega

/-- The first bit distinguishes the lone point from both competitors.
The suffixes play no part in the order. -/
theorem fair_branch {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (lone a b : Ω → Bool) (ha : ∀ ω, a ω = !(lone ω)) (hb : ∀ ω, b ω = !(lone ω))
    (fair : μ.real {ω | lone ω = true} = 1/2) :
    μ.real {ω | a ω < lone ω ∧ b ω < lone ω} = 1/2 := by
  convert fair using 2
  ext ω
  simp only [Set.mem_ofPred_eq,ha,hb]
  cases lone ω <;> decide

theorem edge_tolerance (n : ℕ) (h : 0 < n) :
    (1/2 : ℝ)^n ≤ 1/(n : ℝ) := by
  rw [div_pow,one_pow]
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

theorem harmonic_warning {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A : ℕ → Set Ω) (m : ∀ n, MeasurableSet (A n)) (i : iIndepSet A μ)
    (p : ∀ n, μ.real (A n) = 1/((n : ℝ)+1)) :
    μ (limsup A atTop) = 1 := by
  apply measure_limsup_eq_one m i
  by_contra h
  have hs := ENNReal.summable_toReal h
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  exact hs.congr fun n => by simpa only [Measure.real, Nat.cast_add, Nat.cast_one] using p n

end RandomFinitePartitions
