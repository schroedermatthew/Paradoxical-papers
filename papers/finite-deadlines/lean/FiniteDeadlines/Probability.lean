import FiniteDeadlines.Scores
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! §3.4. A single fixed schedule achieves eventual full capture almost
everywhere for each probability in a prescribed countable collection. -/

namespace FiniteDeadlines
open MeasureTheory Filter
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- The tails of a finite Borel waiting time have arbitrarily small measure. -/
theorem small_tail (ν : Measure X) [IsFiniteMeasure ν] (f : X → ℕ) (hf : Measurable f)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ m : ℕ, ν {x | m < f x} < ε := by
  let s (k : ℕ) := {x | k < f x}
  have hm (k) : NullMeasurableSet (s k) ν :=
    (((measurable_of_countable (fun j => k < j)).comp hf).setOf).nullMeasurableSet
  have empty : ⋂ k, s k = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    exact (lt_irrefl (f x)) (Set.mem_iInter.mp hx (f x))
  obtain ⟨m, h⟩ := exists_measure_iInter_lt hm hε ⟨0, measure_ne_top ν _⟩ empty
  refine ⟨m, lt_of_le_of_lt (measure_mono ?_) h⟩
  exact fun x hx => Set.mem_iInter₂.mpr fun k le => lt_of_le_of_lt le hx

/-- The geometric error budget yields eventual domination by one fixed deadline sequence. -/
theorem fixed_bound (ν : Measure X) [IsFiniteMeasure ν] (T : ℕ → X → ℕ)
    (hm : ∀ n, Measurable (T n)) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ (∀ n, 0 < t n) ∧
      (∀ n, ν {x | t n < T n x} ≤ (2⁻¹ : ℝ≥0∞) ^ (n+1)) ∧
      ∀ᵐ x ∂ν, ∀ᶠ n in atTop, T n x ≤ t n := by
  have pos : 0 < (2⁻¹ : ℝ≥0∞) := by simp
  choose m hm' using fun n => small_tail ν (T n) (hm n) (pos_iff_ne_zero.mpr (pow_ne_zero (n+1) pos.ne'))
  let t (n : ℕ) := n+1 + (Finset.range (n+1)).sup m
  have inc : StrictMono t := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact Nat.add_lt_add_of_lt_of_le (Nat.lt_succ_self _)
      (Finset.sup_le_iff.mpr fun _ hi => Finset.le_sup (Finset.range_mono (Nat.le_succ _) hi))
  let bad (n : ℕ) := {x | t n < T n x}
  have budget (n) : ν (bad n) ≤ (2⁻¹ : ℝ≥0∞) ^ (n+1) := by
    have le : m n ≤ t n :=
      (Finset.le_sup (f := m) (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans
        (Nat.le_add_left _ _)
    exact (measure_mono (fun _ hx => lt_of_le_of_lt le hx)).trans (hm' n).le
  have sum : (∑' n, ν (bad n)) ≠ ∞ := by
    have bound : ∀ n, ν (bad n) ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
      intro n
      exact (budget n).trans (pow_le_pow_of_le_one pos.le (by simp) (Nat.le_succ n))
    exact ((tsum_le_tsum (f := fun n => ν (bad n))
      (g := fun n => (2⁻¹ : ℝ≥0∞) ^ n) bound).trans_lt
      (ENNReal.tsum_geometric_two.trans_lt (by simp))).ne
  exact ⟨t, inc, fun _ => Nat.add_pos_left (Nat.succ_pos _) _, budget,
    (ae_eventually_notMem sum).mono fun _ h => h.mono fun _ h' => le_of_not_gt h'⟩

variable {G : Type*} [Group G] [MulAction G X] [MeasurableConstSMul G X]
variable {F : ℕ → Setoid X}

/-- §3.4. For any given exhaustion and finite measure, no invariance is needed. -/
theorem fixed_schedule (h : Tower G F) (ex : Exhausts G F) (μ : ℕ → Sample G)
    (ν : Measure X) [IsFiniteMeasure ν] :
    ∃ t : ℕ → ℕ, StrictMono t ∧ (∀ n, 0 < t n) ∧
      ∀ᵐ x ∂ν, ∀ᶠ n in atTop, Captures (F (t n)) (μ n).support x ∧
        (μ n).M (F (t n)) x = 1 ∧ (μ n).Q (F (t n)) x = 1 := by
  choose T hm spec using fun n => first_stage h ex (μ n).support
  obtain ⟨t, inc, pos, _, good⟩ := fixed_bound ν T hm
  refine ⟨t, inc, pos, good.mono fun x hx => hx.mono fun n hn => ?_⟩
  have hit := (spec n x _).mp hn
  exact ⟨hit, (μ n).full_scores _ _ hit⟩

/-- §3.4. One schedule for countably many probabilities, by a positive weighted sum. -/
theorem countable_fixed_schedule (h : Tower G F) (ex : Exhausts G F) (μ : ℕ → Sample G)
    (ν : ℕ → Measure X) [∀ i, IsProbabilityMeasure (ν i)] :
    ∃ t : ℕ → ℕ, StrictMono t ∧ (∀ n, 0 < t n) ∧
      ∀ i, ∀ᵐ x ∂ν i, ∀ᶠ n in atTop, Captures (F (t n)) (μ n).support x ∧
        (μ n).M (F (t n)) x = 1 ∧ (μ n).Q (F (t n)) x = 1 := by
  let w (i : ℕ) := (2⁻¹ : ℝ≥0∞) ^ i
  let mixture := Measure.sum fun i => w i • ν i
  have : IsFiniteMeasure mixture := by
    constructor
    simp [mixture, w]
  obtain ⟨t, inc, pos, good⟩ := fixed_schedule h ex μ mixture
  refine ⟨t, inc, pos, fun i => ?_⟩
  have hw : w i ≠ 0 := pow_ne_zero _ (by simp)
  exact (Measure.ae_ennreal_smul_measure_iff hw).mp ((Measure.ae_sum_iff.mp good) i)

end FiniteDeadlines
