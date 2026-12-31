import Paper8.SeriesAmbient
import Paper8.SeriesKernels
import Paper8.WreathComparison
import Paper8.IndexApplications
import Paper8.NilGrowth

/-! Theorem A as one statement. For each alternative, the groups,
quotients and bounds are chosen before the action and open set. -/

namespace Paper8
variable {G Q : Type} [Group G] [Group Q]

/-- The five group hypotheses of Theorem A in manuscript order. -/
inductive Criterion (G : Type) [Group G] : Prop where
  | growth {Q : Type} [Group Q] [Infinite Q] (π : G →* Q) (hs : Function.Surjective π)
      (ht : ∃ p, 0 < p ∧ Towers Q p) (h : ∃ b, SubgroupGrowth π b)
  | subgroup (h : SubgroupTowers G)
  | wreath {L Q I : Type} [Group L] [Group Q] [Infinite Q] [MulAction Q I]
      (e : G ≃* Wreath L Q I) (ht : ∃ p, 0 < p ∧ Towers Q p)
      (horb : ∀ i : I, (MulAction.orbit Q i).Infinite)
  | kernel {Q : Type} [Group Q] [Infinite Q] (π : G →* Q) (hs : Function.Surjective π)
      (ht : ∃ p, 0 < p ∧ Towers Q p)
      (h : Hypercentral π.ker ∨ Group.IsSolvable π.ker ∧ ∃ r, PruferBound π.ker r)
  | series {Q : Type} [Group Q] (π : G →* Q) (hs : Function.Surjective π)
      (hq : SubgroupTowers Q) (h : HasSeries π.ker AmbientStep)

theorem theoremA [Countable G] (h : Criterion G) : ComparisonProperty G := by
  cases h with
  | growth π hs ht hg => exact comparison_of_growth π hs hg ht
  | subgroup sub => exact comparison_of_subgroup_towers sub
  | wreath e ht horb =>
    exact comparison_of_finite_conjugation _ (surjective_transport (Wreath.onto _ _ _) e)
      ((Wreath.finiteConjugation _ horb).transport e) ht
  | kernel π hs ht ker => exact theoremA_d π hs ht ker
  | series π hs hq series => exact theoremA_e π hs hq series

theorem theoremA_index [Countable G] (H : Subgroup G) [H.FiniteIndex]
    (h : Criterion H) : ComparisonProperty G :=
  finiteIndex_comparison H (theoremA h)

/-- §4.2, nilpotent kernels satisfy the actual growth hypothesis. -/
theorem nilpotent_criterion [Infinite Q] (π : G →* Q) (hs : Function.Surjective π)
    (ht : ∃ p, 0 < p ∧ Towers Q p) [Group.IsNilpotent π.ker] : Criterion G := by
  obtain ⟨b,h⟩ := nilpotent_growth π
  exact .growth π hs ht ⟨b,(polyKernel_iff_subgroupGrowth π b).mp h⟩

theorem HasSeries.trivial (P : Subgroup G → Subgroup G → Prop) : HasSeries ⊥ P :=
  ⟨ℕ,inferInstance,inferInstance,fun _ => ⊥,monotone_const,fun _ => inferInstance,
    fun _ => le_rfl,⟨0,rfl⟩,fun _ => Or.inl rfl⟩

end Paper8
