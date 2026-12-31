import Paper8.SeriesSeven
import Paper8.RankChain
import Paper8.RankOrdinal

/-! Theorem A(d). Hypercentral kernels use Lemma 3 at a central
step. The reversed derived series of a solvable finite-Prüfer-rank
kernel satisfies the stronger ambient conjugation assumption. -/

open scoped commutatorElement
namespace Paper8
variable {G R Q : Type} [Group G] [Group R] [Group Q]

theorem finiteConjugation_of_central (ψ : R →* Q) (A : Subgroup R)
    (comm : ∀ x ∈ A, ∀ y ∈ ψ.ker, x * y = y * x) : FiniteConjugation ψ A := by
  intro S T hs ht
  refine ⟨T,ht,fun p h => ⟨1,h,fun i => ⟨(mul_one _).symm,?_⟩⟩⟩
  intro s hS a hT
  have mem : (h i)⁻¹ * s * h i ∈ ψ.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,hs _ hS,mul_one,inv_mul_cancel]
  rw [← comm a (ht a hT) _ mem,mul_inv_cancel_right]
  exact hT

theorem firstStep_of_central (π : G →* Q) (M B : Subgroup G)
    (h : ∀ x ∈ B, ∀ y ∈ π.ker, ⁅x,y⁆ ∈ M) : FirstStep π M B := by
  intro n nb sub
  left
  apply finiteConjugation_of_central
  let ρ := QuotientGroup.mk' M
  rintro _ ⟨x,hx,rfl⟩ y hy
  obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective M y
  have hw : w ∈ π.ker := hy
  rw [← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement]
  change ⁅x,w⁆ ∈ ρ.ker
  rw [show ρ.ker = M from QuotientGroup.ker_mk' _]
  exact h x hx w hw

theorem comparison_hypercentral [Countable G] [Infinite Q] (π : G →* Q)
    (hs : Function.Surjective π) (ht : ∃ p, 0 < p ∧ Towers Q p) (h : Hypercentral π.ker) :
    ComparisonProperty G := by
  intro X _ _ _ _ _ _ _ hm ha _ V hv hne
  have hq := subgroup_of_towers ht
  refine Series.finish π hs hq hm ha hv hne ?_
  refine hypercentral_chain π.ker h (Series.Stage V) (Series.start G V) ?_
    (Series.limit π hs hq hm ha hv hne)
  intro M B n nb le sub comm
  exact Series.first_step π hs ht hm ha hv hne M B le sub (firstStep_of_central π M B comm)

theorem comparison_solvable (π : G →* Q) (hs : Function.Surjective π)
    (hq : SubgroupTowers Q) [Group.IsSolvable π.ker] {r : ℕ} (h : PruferBound π.ker r) :
    ComparisonProperty G := by
  intro X _ _ _ _ _ _ _ hm ha _ V hv hne
  refine Series.finish π hs hq hm ha hv hne ?_
  refine solvable_chain π.ker h (Series.Stage V) (Series.start G V) ?_
  intro M B n nb le sub good
  exact Series.rank_step π hs hq hm ha hv hne M B le sub (by intro; exact good)

theorem theoremA_d [Countable G] [Infinite Q] (π : G →* Q)
    (hs : Function.Surjective π) (ht : ∃ p, 0 < p ∧ Towers Q p)
    (h : Hypercentral π.ker ∨ Group.IsSolvable π.ker ∧ ∃ r, PruferBound π.ker r) :
    ComparisonProperty G := by
  rcases h with hyp | ⟨sol,r,rank⟩
  · exact comparison_hypercentral π hs ht hyp
  · exact comparison_solvable π hs (subgroup_of_towers ht) rank

theorem theoremA_d_index [Countable G] [Infinite Q] (H : Subgroup G) [H.FiniteIndex]
    (π : H →* Q) (hs : Function.Surjective π) (ht : ∃ p, 0 < p ∧ Towers Q p)
    (h : Hypercentral π.ker ∨ Group.IsSolvable π.ker ∧ ∃ r, PruferBound π.ker r) :
    ComparisonProperty G :=
  finiteIndex_comparison H (theoremA_d π hs ht h)

end Paper8
