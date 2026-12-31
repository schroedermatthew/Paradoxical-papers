import Paper9.StabilizerGa
import Paper9.TowerFinal
import Paper9.MeanGroups

/-! §8.5. Theorem G(a) and its two special cases with the full
amenability and tower arguments. -/

open TopologicalSpace MeasureTheory
namespace Paper9
open Embed Tower

variable {G X : Type} [Group G] [MetricSpace X] [CompactSpace X] [Nonempty X]
    [PerfectSpace X] [TotallyDisconnectedSpace X] [MulAction G X]
    [ContinuousConstSMul G X] [MeasurableSpace X] [BorelSpace X]

theorem theoremGa [Countable G] (dim : CJMST) (p : LocallyVirtuallyPolycyclic G)
    (cs : (Set.range (MulAction.stabilizer G (α := X))).Countable)
    (hm : MulAction.IsMinimal G X) :
    SingleHomeomorphism (Orbit G (X := X)) :=
  (theoremE' hm (lemma28 hm cs) p.amenable).mpr (theoremFa dim p cs)

theorem theoremGa_poly (dim : CJMST) (p : VirtuallyPolycyclic G)
    (hm : MulAction.IsMinimal G X) :
    SingleHomeomorphism (Orbit G (X := X)) := by
  have := p.countable_group
  have := p.countable
  exact theoremGa dim p.localize (Set.to_countable _) hm

theorem theoremGa_abelian [Countable G] (dim : CJMST)
    (A : Subgroup G) [A.FiniteIndex] [IsMulCommutative A]
    (hm : MulAction.IsMinimal G X) :
    SingleHomeomorphism (Orbit G (X := X)) :=
  theoremGa dim (local_virtually_abelian A)
    (virtually_abelian_stabilizers hm A) hm

end Paper9
