import SubexponentialRanks.Moves
import SubexponentialRanks.Layers
import SubexponentialRanks.TwoLevels
import SubexponentialRanks.FreeAction
import SubexponentialRanks.Gap
import SubexponentialRanks.Gluing
import SubexponentialRanks.Predict

/-! # Boundary examples and axiom inventory -/

open Set
namespace SubexponentialRanks.Audit

def step (x y : ℕ) := y = x+1

theorem graph : LocallyFinite step :=
  ⟨measurable_of_countable _,fun x => finite_singleton (x+1)⟩

theorem cost : Unbounded step id := by
  refine ⟨measurable_id, ?_⟩
  intro z hz n
  have e (i : ℕ) : i ≤ z i := by
    induction i with
    | zero => omega
    | succ i ih =>
      have h : z (i+1) = z i + 1 := hz i
      omega
  exact ⟨n+1, e (n+1)⟩

theorem example_ranks : ∃ u, Ranks step u := (lemma1 graph).2 ⟨_,cost⟩

theorem example_test : Tests step := theoremA_bc ⟨_,cost⟩

/-- No single finite-range function can do all the work on this example. -/
theorem no_fixed (u : ℕ → ℤ) (h : (Set.range u).Finite) : ¬ ∀ n, u n < u (n+1) :=
  fun s => Set.infinite_range_of_injective (strictMono_nat_of_lt_succ s).injective h

#print axioms lemma1
#print axioms theoremA_forward
#print axioms mistakes
#print axioms proposition3_of_marks
#print axioms ranks_of_pieces
#print axioms lemma7
#print axioms level_bound
#print axioms no_ranks_subdivision
#print axioms corollary9_tests
#print axioms proposition10_forward

#print axioms Orbit.lemma2
#print axioms Marking.starting
#print axioms proposition3
#print axioms proposition3_domain
#print axioms layers
#print axioms Shift.lemma8
#print axioms Shift.Binary.binary_gap
#print axioms Shift.Binary.quantitative
#print axioms Shift.theoremB
#print axioms Shift.sharpness
#print axioms Shift.proposition10_counterexample

#print axioms SubexponentialRanks.theoremA
#print axioms SubexponentialRanks.theoremB
#print axioms SubexponentialRanks.common_witness
#print axioms SubexponentialRanks.all_paths
#print axioms lemma4
#print axioms lemma5
#print axioms lemma6
#print axioms SubexponentialRanks.lemma8
#print axioms corollary9
#print axioms proposition10
#print axioms Moves.ranks
#print axioms Moves.orbit

end SubexponentialRanks.Audit
