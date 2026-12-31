import Paper8.SubgroupMoves
import Paper8.SubgroupCosets
import Paper8.SubgroupMass

/-! Section 4.1. The strict counting inequality for Theorem A(b).
The hypothesis is a finite return cover of C. Neither compactness of
C nor continuity of the action is needed until the greedy construction. -/

open scoped Classical Pointwise
namespace Paper8

theorem subgroup_count {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
    [Nonempty X] (h : SubgroupTowers G) (ha : TopologicallyAmenable G X)
    {F : Finset G} {C : Set X} (hf : ReturnCover F C) :
    ∃ (p : ℕ) (q : Fin p → G) (U : Fin p → Set X) (D : Finset G),
      (∀ i, IsOpen (U i)) ∧ (∀ x : X, ∃ i, (q i)⁻¹ • x ∈ U i) ∧
      ∀ x : X, (∑ i : Fin p, ((D⁻¹ * D).filter fun g => g • x ∈ U i).card) <
        (D.filter fun d => d • x ∈ C).card := by
  obtain ⟨H,p,S,D,hp,t,lower,rep⟩ := SubgroupCase.moves h hf
  obtain ⟨A,q,color,cover,sep⟩ := SubgroupCase.cosets t S (D⁻¹ * D) rep
  obtain ⟨U,ho,hc,upper⟩ := SubgroupCase.sources ha hp S (D⁻¹ * D) A q color cover sep
  exact ⟨p,q,U,D,ho,hc,fun x => (upper x).trans_lt (lower x)⟩


namespace SubgroupTowers

variable {G : Type} [Group G]

/-- An infinite normal subgroup with towers suffices for (b). -/
theorem of_normal (H : Subgroup G) [H.Normal] [Infinite H] {p : ℕ}
    (hp : 0 < p) (t : Towers H p) : SubgroupTowers G := by
  intro S _
  refine ⟨H,p,hp,t,?_⟩
  have hi : (H : Set G).Infinite := Set.infinite_coe_iff.mp inferInstance
  exact hi.mono fun x hx s _ => (inferInstance : H.Normal).conj_mem x hx s

/-- This applies to directed unions of infinite subgroups with towers.
The tower bound may depend on the finite test. -/
theorem of_local (localTowers : ∀ S : Finset G, S.Nonempty →
    ∃ (H : Subgroup G) (p : ℕ), (↑S : Set G) ⊆ H ∧ Infinite H ∧ 0 < p ∧ Towers H p) :
    SubgroupTowers G := by
  intro S hS
  obtain ⟨H,p,sub,inf,hp,t⟩ := localTowers S hS
  refine ⟨H,p,hp,t,?_⟩
  have hi : (H : Set G).Infinite := Set.infinite_coe_iff.mp inf
  exact hi.mono fun x hx s hs => H.mul_mem (H.mul_mem (sub hs) hx) (H.inv_mem (sub hs))

end SubgroupTowers
end Paper8
