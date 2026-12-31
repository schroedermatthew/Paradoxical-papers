import SparseErrors.NewAudit
import SparseErrors.Six
import SparseErrors.AllSets
import SparseErrors.Axis

/-! # Audit the full implications and a repeated-site test -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise

#print axioms Experiment.refresh
#print axioms Experiment.restrict
#print axioms Experiment.at_sites
#print axioms Experiment.average
#print axioms Experiment.one_color
#print axioms Experiment.successive
#print axioms Experiment.independent_sites
#print axioms lemma1
#print axioms Priority.independent_slots
#print axioms Priority.fixing
#print axioms lemma2
#print axioms finite_stages
#print axioms theoremsAB
#print axioms OnSet.pull
#print axioms Hyperfinite.glue
#print axioms OnSet.cover
#print axioms proposition6
#print axioms all_subsets
#print axioms Axis.limit
#print axioms Axis.visits

namespace Audit
local instance : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)

#check theoremsAB one_folner (fun _ => (Set.univ : Set Unit)) rfl (fun _ => MeasurableSet.univ)

/-- The two moves give different slots in §3, but must see the same vector
as a site label in §2. The event of reading unequal site labels has zero probability. -/
example : Experiment.initial both (fun _ : Unit => fun l : ↥both → Fin 2 =>
    ∃ a b, l a ≠ l b) () = 0 := by
  have same (a b : ↥both) : Experiment.site both () a = Experiment.site both () b :=
    Subtype.ext (Subsingleton.elim ..)
  have none (l : ↥(both.image (· • ())) → Fin 2) :
      ¬ ∃ a b, (l ∘ Experiment.site both ()) a ≠ (l ∘ Experiment.site both ()) b := by
    rintro ⟨a,b,e⟩
    exact e (congrArg l (same a b))
  simp only [Experiment.initial,Experiment.bit,Experiment.mean,none,ite_false,
    Finset.sum_const_zero,zero_div]

end Audit
end SparseErrors
