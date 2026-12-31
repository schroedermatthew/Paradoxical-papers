import ExceptionalSets.HaarAverage
import ExceptionalSets.Conclusion
import ExceptionalSets.AllLevels
import ExceptionalSets.UnitExample
import ExceptionalSets.Graphs
import ExceptionalSets.Weaker

/-! # Boundary checks for the blocking and collision arguments -/
open Set ExceptionalSets
variable {p : ℕ} [Fact p.Prime]

#print axioms ExceptionalSets.Exhaustion.measurable_wait
#print axioms ExceptionalSets.Exhaustion.exceptional_iff
#print axioms ExceptionalSets.lemma2
#print axioms ExceptionalSets.minimal_blocker
#print axioms ExceptionalSets.theorem1_core
#print axioms ExceptionalSets.independent_power
#print axioms ExceptionalSets.collision
#print axioms ExceptionalSets.prefix_count
#print axioms ExceptionalSets.lemma4
#print axioms ExceptionalSets.lemma3
#print axioms ExceptionalSets.lemma3_full
#print axioms ExceptionalSets.pull_count
#print axioms ExceptionalSets.local_count
#print axioms ExceptionalSets.box_limit
#print axioms ExceptionalSets.theorem1_count
#print axioms ExceptionalSets.LocalBound.sqrt_estimate

example (T : Pair p) : Blocks T univ := by
  intro s _ w _ _ x
  refine ⟨x,mem_univ _,mem_iUnion.mpr ⟨⟨0,Nat.succ_pos w.len⟩,?_⟩⟩
  change x ∈ ball s (w.atTime 0 x)
  rw [w.start]
  exact rfl

example (u : ℤ_[p]ˣ) : ¬ Blocks (generators u) ∅ := by
  intro block
  obtain ⟨x,h,_⟩ := block 1 le_rfl _ _ (shift_returns u) 0
  exact h

-- A finite-order multiplier need not separate the binary sums at any power.
example (h : ℕ) : ¬ Independent (1 : ℤ_[p]ˣ) h := by
  let v : Fin 2 → Bool := ![true,false]
  let w : Fin 2 → Bool := ![false,true]
  intro ind
  have e : binary (1 : ℤ_[p]ˣ) h 2 v = binary 1 h 2 w := by
    simp [binary,v,w]
  have bad := congrFun (ind 2 e) 0
  simp [v,w] at bad

#print axioms ExceptionalSets.Move.visits_le
#print axioms ExceptionalSets.Layer.next
#print axioms ExceptionalSets.Layer.protect
#print axioms ExceptionalSets.lemma5
#print axioms ExceptionalSets.lemma5_full
#print axioms ExceptionalSets.charge_cards
#print axioms ExceptionalSets.lemma6_finite
#print axioms ExceptionalSets.lemma6
#print axioms ExceptionalSets.Gauge.dimH
#print axioms ExceptionalSets.theorem1
#print axioms ExceptionalSets.Graphs.lemma2
#print axioms ExceptionalSets.UnitShift.exceptional
