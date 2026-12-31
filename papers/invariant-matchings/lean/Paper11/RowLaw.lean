import Paper11.BlockWeights
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Paper 11: the random marks at one vertex (Section 6.5)

A row consists of the index `k` of a block and a bijection `p` from the `d` slots of a vertex onto the positions `0, …, h` in the block. Slot `a` has the
mark `k + p a`. At the root the row `(k, p)` has the probability `β k / d!`. At a vertex that is entered through the slot `a` with the mark `r` the
probability is conditioned on `k + p a = r`. The slot has the mark `r` with probability `χ r / d`.
-/

namespace Paper11

open Finset MeasureTheory

/-- The index of the block at a vertex and the positions of its slots in the block. -/
abbrev Row (d : ℕ) := ℤ × Equiv.Perm (Fin d)

namespace Row

variable {d : ℕ}

/-- The mark of the slot `a`. -/
def mark (ρ : Row d) (a : Fin d) : ℤ := ρ.1 + (ρ.2 a : ℕ)

/-- The probability of a row at the root, or given the mark of the slot through which the vertex is entered. -/
def wt : Option (Fin d × ℤ) → Row d → ℚ
  | none, ρ => β d ρ.1 / d.factorial
  | some (a, r), ρ => if ρ.mark a = r then β d ρ.1 / d.factorial / (χ d r / d) else 0

theorem wt_nonneg (o : Option (Fin d × ℤ)) (ρ : Row d) : 0 ≤ wt o ρ := by
  rcases o with _ | ⟨a, r⟩
  · exact div_nonneg (β_pos d _).le (by positivity)
  · by_cases h : ρ.mark a = r
    · have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) a.2
      rw [wt, ite_eq_left h]
      exact div_nonneg (div_nonneg (β_pos d _).le (by positivity)) (div_nonneg (χ_pos hd r).le (by positivity))
    · rw [wt, ite_eq_right h]

/-- The total weight of the rows with the mark `r` in the slot `a`. -/
theorem sum_mark (a : Fin d) (r : ℤ) : ∑ p : Equiv.Perm (Fin d), β d (r - (p a : ℕ)) / d.factorial = χ d r / d := by
  have hd : (d : ℚ) ≠ 0 := by have := a.2; exact_mod_cast (by omega : d ≠ 0)
  rw [← Finset.sum_div, sum_perm_apply (fun j => β d (r - (j : ℕ))) a, ← χ]
  have h1 : (d.factorial : ℚ) ≠ 0 := by exact_mod_cast d.factorial_ne_zero
  field_simp

/-- The rows with a given mark in a given slot are determined by the bijection. -/
theorem hasSum_of_mark (a : Fin d) (r : ℤ) (f : Row d → ℝ) (hf : ∀ ρ, ρ.mark a ≠ r → f ρ = 0) :
    HasSum f (∑ p : Equiv.Perm (Fin d), f (r - (p a : ℕ), p)) := by
  have h1 : Function.Injective fun p : Equiv.Perm (Fin d) => ((r - (p a : ℕ), p) : Row d) := fun p q h => congrArg Prod.snd h
  refine (h1.hasSum_iff fun ρ hρ => hf ρ fun h => hρ ⟨ρ.2, ?_⟩).1 (hasSum_fintype _)
  refine Prod.ext ?_ rfl
  change r - ((ρ.2 a : ℕ) : ℤ) = ρ.1
  rw [← h, mark]; ring

theorem hasSum_wt (hd : 0 < d) (o : Option (Fin d × ℤ)) : HasSum (fun ρ => (wt o ρ : ℝ)) 1 := by
  rcases o with _ | ⟨a, r⟩
  · -- a product of the weights of the blocks and the uniform weights
    have h1 : HasSum (fun p : Equiv.Perm (Fin d) => ((d.factorial : ℝ))⁻¹) 1 := by
      have h2 := hasSum_fintype fun _ : Equiv.Perm (Fin d) => ((d.factorial : ℝ))⁻¹
      rwa [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ (by exact_mod_cast d.factorial_ne_zero)] at h2
    have h2 := (hasSum_β d).mul h1
      ((hasSum_β d).summable.mul_of_nonneg h1.summable (fun k => show (0 : ℝ) ≤ (β d k : ℝ) by exact_mod_cast (β_pos d k).le)
        fun _ => show (0 : ℝ) ≤ ((d.factorial : ℝ))⁻¹ by positivity)
    rw [mul_one] at h2
    refine h2.congr_fun fun ρ => ?_
    rw [wt]; push_cast; rfl
  · have h1 := hasSum_of_mark a r (fun ρ => (wt (some (a, r)) ρ : ℝ)) fun ρ hρ => by rw [wt, ite_eq_right hρ]; simp
    have h2 : ∑ p : Equiv.Perm (Fin d), (wt (some (a, r)) (r - (p a : ℕ), p) : ℝ) = 1 := by
      have h3 : ∀ p : Equiv.Perm (Fin d), wt (some (a, r)) (r - (p a : ℕ), p) = β d (r - (p a : ℕ)) / d.factorial / (χ d r / d) := fun p => by
        rw [wt, ite_eq_left (by rw [mark]; ring)]
      have h4 : (χ d r / d : ℚ) ≠ 0 := (div_pos (χ_pos hd r) (by exact_mod_cast hd)).ne'
      have h5 : ∑ p : Equiv.Perm (Fin d), wt (some (a, r)) (r - (p a : ℕ), p) = 1 := by
        rw [sum_congr rfl fun p _ => h3 p, ← Finset.sum_div, sum_mark, div_self h4]
      exact_mod_cast h5
    rwa [h2] at h1

instance : MeasurableSpace (Row d) := ⊤
instance : DiscreteMeasurableSpace (Row d) := ⟨fun _ => trivial⟩

/-- The law of the row at a vertex. -/
noncomputable def pmf (hd : 0 < d) (o : Option (Fin d × ℤ)) : PMF (Row d) := ⟨fun ρ => ENNReal.ofReal (wt o ρ), by
  have h1 := hasSum_wt hd o
  have h2 : ∑' ρ, ENNReal.ofReal (wt o ρ : ℝ) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun ρ => by exact_mod_cast wt_nonneg o ρ) h1.summable, h1.tsum_eq, ENNReal.ofReal_one]
  rw [← h2]
  exact CompleteLattice.summable.hasSum⟩

/-- The law of the row as a measure. -/
noncomputable def law (hd : 0 < d) (o : Option (Fin d × ℤ)) : Measure (Row d) := (pmf hd o).toMeasure

instance (hd : 0 < d) (o : Option (Fin d × ℤ)) : IsProbabilityMeasure (law hd o) := PMF.toMeasure.isProbabilityMeasure _

theorem law_singleton (hd : 0 < d) (o : Option (Fin d × ℤ)) (ρ : Row d) : law hd o {ρ} = ENNReal.ofReal (wt o ρ) :=
  PMF.toMeasure_apply_singleton _ _ (MeasurableSet.of_discrete)

/-- **The mark of a fixed slot at the root.** It is `r` with probability `χ r / d`. -/
theorem law_mark (hd : 0 < d) (a : Fin d) (r : ℤ) : law hd none {ρ | ρ.mark a = r} = ENNReal.ofReal (χ d r / d : ℚ) := by
  have h1 : law hd none {ρ | ρ.mark a = r} = ∑' ρ, Set.indicator {ρ | ρ.mark a = r} (fun ρ => ENNReal.ofReal (wt none ρ)) ρ :=
    PMF.toMeasure_apply _ MeasurableSet.of_discrete
  have h2 : ∀ ρ : Row d, Set.indicator {ρ | ρ.mark a = r} (fun ρ => ENNReal.ofReal (wt none ρ : ℝ)) ρ =
      ENNReal.ofReal (if ρ.mark a = r then (wt none ρ : ℝ) else 0) := fun ρ => by
    by_cases h : ρ.mark a = r
    · rw [Set.indicator_of_mem h, ite_eq_left h]
    · rw [Set.indicator_of_notMem h, ite_eq_right h, ENNReal.ofReal_zero]
  have h3 := hasSum_of_mark a r (fun ρ => if ρ.mark a = r then (wt none ρ : ℝ) else 0) fun ρ hρ => ite_eq_right hρ
  rw [h1, tsum_congr h2, ← ENNReal.ofReal_tsum_of_nonneg (fun ρ => ?_) h3.summable, h3.tsum_eq]
  · congr 1
    rw [← sum_mark a r]
    push_cast
    refine sum_congr rfl fun p _ => ?_
    rw [ite_eq_left (by rw [mark]; ring), wt]
    push_cast; rfl
  · split_ifs
    · exact_mod_cast wt_nonneg none ρ
    · exact le_rfl

/-- The row with the bijection of `ρ` that has the mark `r` in the slot `a`. -/
def fix (a : Fin d) (r : ℤ) (ρ : Row d) : Row d := (r - (ρ.2 a : ℕ), ρ.2)

theorem mark_fix (a : Fin d) (r : ℤ) (ρ : Row d) : (fix a r ρ).mark a = r := by rw [mark, fix]; ring

theorem fix_eq_iff (a : Fin d) (r : ℤ) (ρ σ : Row d) : fix a r ρ = σ ↔ σ.mark a = r ∧ ρ.2 = σ.2 := by
  constructor
  · rintro rfl
    exact ⟨mark_fix a r ρ, rfl⟩
  · rintro ⟨h1, h2⟩
    refine Prod.ext ?_ h2
    change r - ((ρ.2 a : ℕ) : ℤ) = σ.1
    rw [h2, ← h1, mark]; ring

/-- The probability of a bijection, given the mark of the slot through which the vertex is entered. -/
theorem law_snd (hd : 0 < d) {a : Fin d} {r : ℤ} {σ : Row d} (hσ : σ.mark a = r) :
    law hd (some (a, r)) {ρ | ρ.2 = σ.2} = ENNReal.ofReal (wt none σ / (χ d r / d) : ℚ) := by
  have h1 : law hd (some (a, r)) {ρ | ρ.2 = σ.2} = ∑' ρ, Set.indicator {ρ | ρ.2 = σ.2} (fun ρ => ENNReal.ofReal (wt (some (a, r)) ρ)) ρ :=
    PMF.toMeasure_apply _ MeasurableSet.of_discrete
  have h0 : wt (some (a, r)) σ = wt none σ / (χ d r / d) := ite_eq_left hσ
  rw [h1, tsum_eq_single σ, Set.indicator_of_mem rfl, h0]
  intro ρ hρ
  by_cases h2 : ρ.2 = σ.2
  · have h3 : ρ.mark a ≠ r := fun h3 => hρ (((fix_eq_iff a r ρ ρ).2 ⟨h3, rfl⟩).symm.trans ((fix_eq_iff a r ρ σ).2 ⟨hσ, h2⟩))
    rw [Set.indicator_of_mem h2, wt, ite_eq_right h3, Rat.cast_zero, ENNReal.ofReal_zero]
  · exact Set.indicator_of_notMem h2 _

end Row

end Paper11
