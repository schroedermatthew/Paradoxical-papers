import Paper9.TowerCompare
import Paper9.TowerCriterion
import Paper9.SweepCapture

/-! Theorem E. All the tower, comparison, extension and realization
inputs of the criterion are supplied here. -/
namespace Paper9
open Tower Embed

theorem theoremE' {G X : Type} [Group G] [Countable G] [MetricSpace X] [CompactSpace X]
    [Nonempty X] [PerfectSpace X] [TotallyDisconnectedSpace X] [MulAction G X]
    [ContinuousConstSMul G X] [MeasurableSpace X] [BorelSpace X]
    (hm : MulAction.IsMinimal G X) (b : Boundary G X) (h : Amenable G) :
    SingleHomeomorphism (Orbit G (X := X)) ↔ EmbedsE0 (Orbit G (X := X)) := by
  have c := lemma17 h b
  exact theoremE hm b c (smoothing h hm c)

end Paper9
