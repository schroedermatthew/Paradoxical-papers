import FiniteDeadlines.Union
import FiniteDeadlines.Metabelian

/-! # §§3.3–3.4. Both exhaustions using the proof of [P2M, Theorem 1.1] -/
noncomputable section
open Finset Filter
open scoped Classical
namespace FiniteDeadlines
namespace Lattice

open Binary

theorem hyperfinite {G X : Type*} [Group G] [Countable G] [MulAction G X]
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableConstSMul G X]
    (h : IsMulCommutative (commutator G)) : Hyperfinite G X :=
  from_union (MetabelianHyperfinite.metabelianOrbit_hyperfinite G X h)

theorem direct_hyperfinite : Hyperfinite Direct (part Direct) := hyperfinite inferInstance

theorem lamp_hyperfinite : Hyperfinite W (part W) := hyperfinite metabelian

theorem direct_exhaustion : AdmissibleExhaustion Direct := admissible direct_hyperfinite

theorem lamp_exhaustion : AdmissibleExhaustion W := admissible lamp_hyperfinite

end Lattice
end FiniteDeadlines
