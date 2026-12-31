import Paper8.ExampleTransfer
import Paper8.RankExampleKernel

/-! §10.4. Topological amenability and absence of invariant probability
for both groups, for any fiber with the specified first projection. -/

open Paper8.Plane
namespace Paper8.Dyadic

variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]

theorem first_projection [MulAction First (Ends.Space × Y)]
    (eq : ∀ (g : First) (y : Ends.Space × Y), (g • y).1 = g.right • y.1) :
    TopologicallyAmenable First (Ends.Space × Y) ∧
    NoInvariantProbability First (Ends.Space × Y) := by
  let : Group.IsSolvable (lamps BS Q) := sol_lamps
  exact ⟨Ends.projection_amenable (lampShift BS Q Q) Prod.fst continuous_fst eq,
    Ends.projection_no_invariant (lampShift BS Q Q) Prod.fst measurable_fst eq⟩

theorem second_projection [MulAction Second (Ends.Space × Y)]
    (eq : ∀ (g : Second) (y : Ends.Space × Y), (g • y).1 = g.right • y.1) :
    TopologicallyAmenable Second (Ends.Space × Y) ∧
    NoInvariantProbability Second (Ends.Space × Y) := by
  let : Group.IsSolvable N := sol_N
  exact ⟨Ends.projection_amenable action Prod.fst continuous_fst eq,
    Ends.projection_no_invariant action Prod.fst measurable_fst eq⟩

end Paper8.Dyadic
