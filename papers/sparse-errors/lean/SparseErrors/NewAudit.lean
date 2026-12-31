import SparseErrors.Trivial
import SparseErrors.Minimize
import SparseErrors.Coloring
import SparseErrors.Audit

/-! # Checks for the reduction to finite labels -/

namespace SparseErrors
open scoped Classical Pointwise
open Priority Accounting

#print axioms Priority.coloring
#print axioms Accounting.minimize
#print axioms Accounting.transition
#print axioms Accounting.run
#print axioms Flow.transfer
#print axioms Priority.Fixing.labeling
#print axioms Priority.shape
#print axioms Priority.keys_card
#print axioms Priority.failure_bound
#print axioms Priority.measurable_win
#print axioms Priority.agreement
#print axioms Priority.merge
#print axioms lemma2_of_labeling
#print axioms theoremsAB_of_labeling
#print axioms theoremsAB_of_fixing
#print axioms Priority.fixing_trivial

namespace Audit

example : Fixing ℤˣ Unit := fixing_trivial fun _ _ => Subsingleton.elim ..

example : (keys both ()).card = 2 := by
  have h : (1 : ℤˣ) ≠ -1 := by
    intro h
    have he := congrArg (fun u : ℤˣ => (u : ℤ)) h
    simp at he
  rw [keys_card]
  simp [both,h]

end Audit
end SparseErrors
