import Paper8.IndexTransfer
import Paper8.Polynomial
import Paper8.DegreeZero

/-! The closing sentence of Theorem A for hypotheses (a) and (b).
The quotient or the tower subgroups can belong to a finite-index
subgroup of the acting group. -/

namespace Paper8

variable {G Q : Type} [Group G] [Group Q]

theorem comparison_of_subgroup_towers (h : SubgroupTowers G) : ComparisonProperty G := by
  intro X _ _ _ _ _ _ _ hm ha _ V hv hne
  exact theoremA_b h hm ha hv hne

theorem comparison_of_growth [Infinite Q] (π : G →* Q) (hs : Function.Surjective π)
    (growth : ∃ b, SubgroupGrowth π b) (ht : ∃ p, 0 < p ∧ Towers Q p) :
    ComparisonProperty G := by
  obtain ⟨b,hb⟩ := growth
  intro X _ _ _ _ _ _ _ hm ha hn V hv hne
  exact theoremA_a π hs ⟨b,(polyKernel_iff_subgroupGrowth π b).mpr hb⟩ hm ha hn ht hv hne

theorem theoremA_a_index [Infinite Q] (H : Subgroup G) [H.FiniteIndex]
    (π : H →* Q) (hs : Function.Surjective π) (growth : ∃ b, SubgroupGrowth π b)
    (ht : ∃ p, 0 < p ∧ Towers Q p) : ComparisonProperty G :=
  finiteIndex_comparison H (comparison_of_growth π hs growth ht)

theorem theoremA_b_index (H : Subgroup G) [H.FiniteIndex]
    (h : SubgroupTowers H) : ComparisonProperty G :=
  finiteIndex_comparison H (comparison_of_subgroup_towers h)

end Paper8
