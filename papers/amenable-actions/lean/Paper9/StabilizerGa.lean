import Paper9.StabilizerVirtAbelian
import Paper9.TowerCriterion

/-! §8.5. Theorem G(a) and its two special cases at the
interface to the two tower estimates of §7. -/

open TopologicalSpace MeasureTheory
namespace Paper9
open Embed Tower

variable {G X : Type} [Group G] [MetricSpace X] [CompactSpace X] [Nonempty X]
    [PerfectSpace X] [TotallyDisconnectedSpace X] [MulAction G X]
    [ContinuousConstSMul G X] [MeasurableSpace X] [BorelSpace X]

theorem theoremGa_using [Countable G] (dim : CJMST) (p : LocallyVirtuallyPolycyclic G)
    (cs : (Set.range (MulAction.stabilizer G (α := X))).Countable)
    (hm : MulAction.IsMinimal G X) (cap : Capture G X) (sm : Smoothing G X) :
    SingleHomeomorphism (Orbit G (X := X)) :=
  (theoremE hm (lemma28 hm cs) cap sm).mpr (theoremFa dim p cs)

theorem theoremGa_poly_using (dim : CJMST) (p : VirtuallyPolycyclic G)
    (hm : MulAction.IsMinimal G X) (cap : Capture G X) (sm : Smoothing G X) :
    SingleHomeomorphism (Orbit G (X := X)) := by
  have := p.countable_group
  have := p.countable
  exact theoremGa_using dim p.localize (Set.to_countable _) hm cap sm

theorem theoremGa_abelian_using [Countable G] (dim : CJMST)
    (A : Subgroup G) [A.FiniteIndex] [IsMulCommutative A]
    (hm : MulAction.IsMinimal G X) (cap : Capture G X) (sm : Smoothing G X) :
    SingleHomeomorphism (Orbit G (X := X)) :=
  theoremGa_using dim (local_virtually_abelian A)
    (virtually_abelian_stabilizers hm A) hm cap sm

end Paper9
