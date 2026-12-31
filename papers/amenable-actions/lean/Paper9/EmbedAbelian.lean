import Paper9.EmbedTheoremA
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! The abelian case of Lemma 25, with no rank bound. A finite
set of generators gives the cyclic series one generator at a time.
The torsion subgroup is finite at each finitely generated stage. -/

open TopologicalSpace Finset
open scoped Classical
namespace Paper9
namespace Polycyclic

variable {G : Type} [CommGroup G]

theorem abelian_finset (F : Finset G) :
    Polycyclic (Subgroup.closure (F : Set G)) := by
  induction F using Finset.induction_on with
  | empty =>
    rw [coe_empty,Subgroup.closure_empty]
    exact .trivial _
  | @insert t F _ ih =>
    rw [coe_insert]
    let H := Subgroup.closure (F : Set G)
    let K := Subgroup.closure (insert t (F : Set G))
    have le : H ≤ K := Subgroup.closure_mono (Set.subset_insert ..)
    let N := H.subgroupOf K
    let g : K := ⟨t,Subgroup.subset_closure (Set.mem_insert ..)⟩
    let π := QuotientGroup.mk' N
    let C := Subgroup.zpowers (π g)
    have mem (u : K) : π u ∈ C := by
      obtain ⟨u,hu⟩ := u
      induction hu using Subgroup.closure_induction with
      | mem u h =>
        rcases h with rfl|h
        · exact Subgroup.mem_zpowers _
        have a : u ∈ H := Subgroup.subset_closure h
        have b : π ⟨u,le a⟩ = 1 := (QuotientGroup.eq_one_iff (N := N) (⟨u,le a⟩ : K)).mpr a
        rw [b]
        exact C.one_mem
      | one => exact (map_one π).symm ▸ C.one_mem
      | mul u v hu hv a b =>
        change π ((⟨u,hu⟩ : K) * ⟨v,hv⟩) ∈ C
        rw [map_mul]
        exact C.mul_mem a b
      | inv u hu a =>
        change π (⟨u,hu⟩ : K)⁻¹ ∈ C
        rw [map_inv]
        exact C.inv_mem a
    have cyc : IsCyclic (K ⧸ N) := by
      apply isCyclic_iff_exists_zpowers_eq_top.mpr
      refine ⟨π g,(Subgroup.eq_top_iff' _).mpr fun q => ?_⟩
      obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective N q
      exact mem u
    exact .step N (ih.subgroup (Subgroup.subgroupOfEquivOfLe le).toMonoidHom (Subgroup.subgroupOfEquivOfLe le).injective)

theorem abelian (G : Type) [CommGroup G] [IsMulFG G] : Polycyclic G := by
  obtain ⟨S,h⟩ := Group.isMulFG_iff (G := G) |>.mp inferInstance
  have p := abelian_finset S
  rw [h] at p
  let e : (⊤ : Subgroup G) ≃* G := Subgroup.topEquiv
  exact p.image e.toMonoidHom e.surjective

end Polycyclic

theorem virtually_of_polycyclic {G : Type} [Group G] (p : Polycyclic G) :
    VirtuallyPolycyclic G := ⟨⊤,inferInstance,p.subgroup _ (⊤ : Subgroup G).subtype_injective⟩

namespace Embed

theorem works_comm (dim : CJMST) (B : Type) [CommGroup B] [Countable B]
    {L : Type} [Group L] [Countable L] (lf : LocallyFiniteGroup L) : Works B L := by
  apply works lf ⊤
  intro K fg
  let N := CommGroup.torsion K
  have t : IsMulTorsion N := by
    intro x
    obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_pow_eq_one.mp ((CommGroup.mem_torsion _).mp x.property)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,Subtype.ext e⟩
  exact ⟨N,inferInstance,CommGroup.finite_of_fg_isMulTorsion N t,
    Or.inr (fun _ e => (CommGroup.mem_torsion _).mpr e),
    dim _ ((virtually_of_polycyclic (Polycyclic.abelian K)).image _ (QuotientGroup.mk'_surjective N))⟩

theorem comm_agreement (dim : CJMST) {A L X : Type} [CommGroup A] [Group L]
    [Countable A] [Countable L] [TopologicalSpace X] [T2Space X] [ZeroDimensionalSpace X]
    [SecondCountableTopology X] [MulAction (A × L) X] [ContinuousConstSMul (A × L) X]
    (lf : LocallyFiniteGroup L)
    (cs : (Set.range (firstStabilizer A L (X := X))).Countable) : Agreement (A × L) X := by
  have p : LocallyVirtuallyPolycyclic A := fun H _ =>
    virtually_of_polycyclic (Polycyclic.abelian H)
  exact product_agreement p.rigid cs fun H => works_comm dim (Residue H) lf

end Embed
end Paper9
