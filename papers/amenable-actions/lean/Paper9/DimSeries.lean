import Paper9.EmbedPoly
import Mathlib.GroupTheory.Solvable

/-! A virtually polycyclic group has a normal finite-index subgroup
with an ambient-normal series of finitely generated abelian factors. -/

open scoped commutatorElement
namespace Paper9

inductive SolSeries {H : Type} [Group H] : Subgroup H → Prop
  | base : SolSeries ⊥
  | step {N M : Subgroup H} [N.Normal] [M.Normal] (i : SolSeries N) (le : N ≤ M)
      (fg : IsMulFG M)
      (comm : ∀ g ∈ M, ∀ h ∈ M, ((g*h : H) : H ⧸ N) = ((h*g : H) : H ⧸ N)) : SolSeries M

theorem Polycyclic.solvable {G : Type} [Group G] (p : Polycyclic G) : Group.IsSolvable G := by
  induction p with
  | trivial G => infer_instance
  | @step G _ N n c _ ih =>
    let _ := c.commGroup
    exact Group.isSolvable_of_subgroup_quotient N

theorem VirtuallyPolycyclic.series {H : Type} [Group H] (p : VirtuallyPolycyclic H) :
    ∃ M : Subgroup H, M.Normal ∧ M.FiniteIndex ∧ SolSeries M := by
  obtain ⟨A,i,a⟩ := id p
  let M := A.normalCore
  have s : Group.IsSolvable M := by
    have := a.solvable
    exact Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective A.normalCore_le)
  refine ⟨M,inferInstance,inferInstance,?_⟩
  let D (k : ℕ) := (Subgroup.derivedSeries M k).map M.subtype
  have normal (k : ℕ) : (D k).Normal := by unfold D; infer_instance
  have liftStep (k : ℕ) : SolSeries (D (k+1)) → SolSeries (D k) := by
    intro ih
    have le : D (k+1) ≤ D k :=
      Subgroup.map_mono (Subgroup.derivedSeries_antitone M (Nat.le_succ k))
    have eq : ⁅D k,D k⁆ = D (k+1) := by
      unfold D
      rw [Subgroup.derivedSeries_succ,Subgroup.map_commutator]
    refine .step ih le (p.all_fg _) ?_
    intro x hx y hy
    have c : ⁅x,y⁆ ∈ D (k+1) := eq ▸ Subgroup.commutator_mem_commutator hx hy
    change QuotientGroup.mk' (D (k+1)) (x*y) = QuotientGroup.mk' (D (k+1)) (y*x)
    rw [map_mul,map_mul,← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr c
  obtain ⟨k,hk⟩ := s.solvable
  have close (j : ℕ) : SolSeries (D j) → SolSeries M := by
    induction j with
    | zero => simp [D,Subgroup.map_top,Subgroup.range_subtype]
    | succ j ih => exact fun h => ih (liftStep j h)
  apply close k
  simpa [D,hk] using (SolSeries.base (H := H))

end Paper9
