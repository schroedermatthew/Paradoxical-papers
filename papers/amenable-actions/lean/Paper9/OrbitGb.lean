import Paper9.OrbitGRestriction
import Paper9.OrbitComponent

/-! Theorem G(b), for a finite-index copy of P × L. The group
and dynamical reductions have no freeness or stabilizer hypotheses. -/

namespace Paper9
open OrbitG Embed

variable {G P L X : Type} [Group G] [Group P] [Group L] [Countable L]
  [MetricSpace X] [MulAction G X] [ContinuousConstSMul G X] [CompactSpace X]
  [Nonempty X] [PerfectSpace X] [TotallyDisconnectedSpace X]

theorem theoremGb (dim : CJMST) (H : Subgroup G) [H.FiniteIndex] (e : (P × L) ≃* H)
    (p : VirtuallyPolycyclic P) (lf : LocallyFiniteGroup L) (hm : MulAction.IsMinimal G X) :
    SingleHomeomorphism (Orbit G (X := X)) := by
  have := p.countable_group
  have := countable_of_product H e
  obtain ⟨M,n,vp,i,s⟩ := product_subgroup H e p lf
  obtain ⟨J,V,c,x₀,ker⟩ := component_of_interior hm M vp
  obtain ⟨k,sim⟩ := s J
  exact c.lift hm (c.reduced hm (theoremFb dim H e p lf) M vp i k sim x₀ ker)

end Paper9
