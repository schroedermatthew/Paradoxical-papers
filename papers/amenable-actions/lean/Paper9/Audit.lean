import Paper9.Examples
import Paper9.Direct
import Paper9.ConcreteEquiv

/-! Theorem checks and tests on the groups of §5. -/

namespace Paper9

#print axioms lemma10
#print axioms lemma11
#print axioms ConditionI.stationary
#print axioms center_finiteIndex
#print axioms abelian_decomposition
#print axioms ConditionI.extension
#print axioms centralPruefer_iff_equiv
#print axioms ProductData.eventual_fix
#print axioms ProductData.exhaustion
#print axioms universal_exhaustion
#print axioms theoremC
#print axioms binary_iff_central
#print axioms kang_jackson_counterexample
#print axioms PrueferLevels.proper_subgroup
#print axioms IsPruefer.binary
#print axioms pruefer_times_finite
#print axioms lamps_fail
#print axioms inverted_pruefer_fails

-- The same group by the direct formula and by classification.
example : Binary (Pruefer 2) := (isPruefer Nat.prime_two).binary
example : Binary (Pruefer 2) := (pruefer_example Nat.prime_two).2.2.1

-- An order-two action by inversion changes the answer.
example : Binary (Pruefer 2 × C2) ∧ ¬ Binary (Inverted (Pruefer 2)) :=
  ⟨pruefer_times_finite Nat.prime_two C2,inverted_pruefer_fails.2⟩

-- A nonempty product would incorrectly exclude the finite case.
example : CentralPruefer C2 :=
  central_pruefer (fun _ => Set.toFinite _) (conditionI_of_finite C2)

-- Infinite direct sums of groups of order two fail even the local test.
example : ¬ LocalTest Lamps := by
  let : Countable Lamps := Multiplicative.ofAdd.surjective.countable
  exact fun h => lamps_fail.1 h.necessary.2

end Paper9
