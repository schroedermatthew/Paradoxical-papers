import Paper9.DimFinish
import Paper9.OrbitGb
import Paper9.OrbitGc

/-! Final specializations of Theorem G with the dimension estimate proved in §8. -/
namespace Paper9
open OrbitG Embed
variable {G P L X : Type} [Group G] [Group P] [Group L] [Countable L]
  [MetricSpace X] [MulAction G X] [ContinuousConstSMul G X] [CompactSpace X]
  [Nonempty X] [PerfectSpace X] [TotallyDisconnectedSpace X]

theorem theoremGb' (H : Subgroup G) [H.FiniteIndex] (e : (P × L) ≃* H)
    (p : VirtuallyPolycyclic P) (lf : LocallyFiniteGroup L) (hm : MulAction.IsMinimal G X) :
    SingleHomeomorphism (Orbit G (X := X)) :=
  theoremGb theorem22 H e p lf hm

theorem theoremGc' [Countable G] (W : Subgroup G) [W.FiniteIndex]
    (lf : LocallyFiniteGroup (W ⧸ Subgroup.center W)) (hm : MulAction.IsMinimal G X) :
    SingleHomeomorphism (Orbit G (X := X)) :=
  theoremGc theorem22 W lf hm

end Paper9
