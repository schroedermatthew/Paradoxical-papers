import Paper8.WreathComparison
import Paper8.WreathValues

/-! Extension of Theorem A(c). Finitely supported lamps allow arbitrary
coordinate orbits, including fixed coordinates and finite orbits of
unbounded sizes. -/

namespace Paper8
variable {Q I : Type} [Group Q] [Infinite Q] [MulAction Q I]

/-- Theorem A(c) for every permutation action of Q on the index set.
The quotient has towers, but the index set has no orbit hypothesis. -/
theorem theoremA_c_all_orbits (G : Type) [Group G] [Countable G] (I : Type)
    [MulAction Q I] [Countable I] [Countable Q] (ht : ∃ p, 0 < p ∧ Towers Q p) :
    ComparisonProperty (Wreath G Q I) :=
  comparison_of_finite_conjugation _ (Wreath.onto G Q I)
    (Wreath.finiteConjugation_all G Q I) ht

/-- The same improvement holds for a finite-index subgroup isomorphic
to a restricted permutational wreath product. -/
theorem theoremA_c_all_orbits_index {Γ G : Type} [Group Γ] [Countable Γ] [Group G]
    (H : Subgroup Γ) [H.FiniteIndex] (e : H ≃* Wreath G Q I)
    (ht : ∃ p, 0 < p ∧ Towers Q p) : ComparisonProperty Γ :=
  finiteIndex_comparison H (comparison_of_finite_conjugation _
    (surjective_transport (Wreath.onto G Q I) e)
    ((Wreath.finiteConjugation_all G Q I).transport e) ht)

end Paper8
