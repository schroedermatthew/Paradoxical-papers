import Paper8.FolnerHall
import Paper8.FolnerMass
import Paper8.FolnerObstruction

/-! §1.1 with the same left Følner condition as in Theorem C. -/

namespace Paper8
variable {G X : Type} [Group G] [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]

theorem noInvariant_of_not_leftFolner (ha : TopologicallyAmenable G X)
    (hn : ¬ LeftFolner G) : NoInvariantProbability G X := by
  obtain ⟨I,_,g,B,cov,dis⟩ := folner_hall hn
  exact Tower.obstruction ha g B cov dis

theorem TopologicallyAmenable.noInvariant_iff [Nonempty X] (ha : TopologicallyAmenable G X) :
    NoInvariantProbability G X ↔ ¬ LeftFolner G :=
  ⟨not_leftFolner_of_noInvariant, noInvariant_of_not_leftFolner ha⟩

end Paper8
