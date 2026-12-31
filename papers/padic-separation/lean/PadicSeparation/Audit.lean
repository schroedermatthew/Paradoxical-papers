import PadicSeparation.Binary
import PadicSeparation.Precision
import PadicSeparation.Mahler
import PadicSeparation.Main

/-! # Checks of the strict threshold, finite and infinite valuations -/
open PadicSeparation

#print axioms PadicSeparation.maxVal_eq
#print axioms PadicSeparation.pigeonhole
#print axioms PadicSeparation.threshold_exact
#print axioms PadicSeparation.theorem1_lower
#print axioms PadicSeparation.lower_floor
#print axioms PadicSeparation.lower_eventually
#print axioms PadicSeparation.measurable_V
#print axioms PadicSeparation.measurable_L
#print axioms PadicSeparation.liminf_lower
#print axioms PadicSeparation.theorem1_left
#print axioms PadicSeparation.L_mono
#print axioms PadicSeparation.simultaneous_of_estimates
#print axioms PadicSeparation.dimension_of_estimates
#print axioms PadicSeparation.common_exception_of_estimates
#print axioms PadicSeparation.binary_value
#print axioms PadicSeparation.binary_example
#print axioms PadicSeparation.factor_bound
#print axioms PadicSeparation.small_finite
#print axioms PadicSeparation.large_count
#print axioms PadicSeparation.derivative_bound
#print axioms PadicSeparation.newton_distance
#print axioms PadicSeparation.lemma3_of_congruence
#print axioms PadicSeparation.difference
#print axioms PadicSeparation.separates_iff
#print axioms PadicSeparation.corollary6_finite
#print axioms PadicSeparation.precision_limsup
#print axioms PadicSeparation.corollary6_of_estimates
#print axioms PadicSeparation.mem_exceptional
#print axioms PadicSeparation.cyl_measure
#print axioms PadicSeparation.degree_cost
#print axioms PadicSeparation.cover_sum
#print axioms PadicSeparation.lemma4_null
#print axioms PadicSeparation.lemma4_dim
#print axioms PadicSeparation.root_outside
#print axioms PadicSeparation.reduced_scale
#print axioms PadicSeparation.eventually_individual
#print axioms PadicSeparation.charge_total
#print axioms PadicSeparation.maximum_le
#print axioms PadicSeparation.proposition5
#print axioms PadicSeparation.estimates_of_inputs

example (x : ℤ_[3]) : ((⌈(2+1 : ℝ)*Real.logb 3 (⌊(2 : ℝ)^(3:ℝ)⌋₊+1)⌉₊-1 : ℕ) : ℕ∞)
    ≤ V 3 2 x := theorem1_lower x (by norm_num) le_rfl

-- Removing the minus one at the binary threshold is false.
example : ¬ ((3 : ℕ) : ℕ∞) ≤ V 0 2 (2 : ℤ_[2]) := by
  rw [binary_example,ENat.natCast_le_natCast]
  decide

-- An exact polynomial zero must be treated as infinite.
example : maxVal 2 1 (0 : ℤ_[2]) = ⊤ := by
  let c : Coeff 2 := fun i => if i = 1 then 1 else 0
  have ne : c ≠ 0 := fun h => by simpa [c] using congrFun h 1
  have bd : bounded 1 c := by intro i; unfold c; split <;> norm_num
  have h := le_maxVal ne bd (0 : ℤ_[2])
  have e : value (0 : ℤ_[2]) c = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases a : i = 1
    · subst i; simp
    · simp [c,a]
  rw [e,ν,ite_eq_left rfl] at h
  exact top_unique h

-- At the unit 1, moving a lamp by one position leaves its value unchanged.
example : precision (1 : ℤ_[2]ˣ) 1 = ⊤ := by
  let u : ℤ_[2]ˣ := 1
  let a : Lamps 1 := fun i => ⟨if i = 0 then 1 else 0, by split <;> norm_num⟩
  let b : Lamps 1 := fun i => ⟨if i = 1 then 1 else 0, by split <;> norm_num⟩
  have diff : a ≠ b := fun h => by
    have e := congrArg (fun t : Lamps 1 => (t 0).val) h
    simp [a,b] at e
  have e : translation u a = translation u b := by
    simp [translation,value,raw,u,a,b]
  change precision u 1 = ⊤
  rw [precision,dite_eq_right]
  rintro ⟨s,h⟩
  exact diff (h (congrArg (PadicInt.toZModPow s) e))
#print axioms PadicSeparation.evaluations
#print axioms PadicSeparation.records_card
#print axioms PadicSeparation.encode_sizes
#print axioms PadicSeparation.separate
#print axioms PadicSeparation.bin_cost
#print axioms PadicSeparation.count_grid
#print axioms PadicSeparation.lemma2
#print axioms PadicSeparation.discr_congruence
#print axioms PadicSeparation.discr_abs
#print axioms PadicSeparation.lemma3
#print axioms PadicSeparation.discr_valuation
#print axioms PadicSeparation.discriminants
#print axioms PadicSeparation.upper_outside
#print axioms PadicSeparation.estimates
#print axioms PadicSeparation.theorem1
#print axioms PadicSeparation.corollary6
#print axioms PadicSeparation.multipliers
