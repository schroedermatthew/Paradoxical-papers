import Paper9.EmbedTorsionBase
import Paper9.EmbedTheoremA

/-! The infinite cyclic step and the virtually polycyclic case
of the product hypothesis in §8.3. -/

open TopologicalSpace
open scoped Classical
namespace Paper9
open Embed
variable {G : Type} [Group G]

theorem Embed.cyclic_extension (H : Subgroup G) [H.Normal] [IsMulFG H]
    [Infinite (G ⧸ H)] (t : G) (gen : Subgroup.zpowers (QuotientGroup.mk' H t) = ⊤)
    (h : HasTF H) : HasTF G := by
  obtain ⟨U,fu,tf⟩ := h
  obtain ⟨C,fc,hc,le⟩ := shrink U
  have := char_normal H C
  refine ⟨_,lift_index H C t gen,?_⟩
  intro g hg e
  obtain ⟨a,ha,z,hz,rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hg
  obtain ⟨u,hu,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  let π := QuotientGroup.mk' H
  have nz : ¬IsOfFinOrder (π t) := by
    have eq : orderOf (π t) = 0 :=
      Infinite.orderOf_eq_zero_of_forall_mem_zpowers fun x => by
        change x ∈ Subgroup.zpowers (QuotientGroup.mk' H t)
        rw [gen]
        trivial
    exact fun h => (orderOf_pos_iff.mpr h).ne' eq
  obtain ⟨k,hk,ek⟩ := isOfFinOrder_iff_pow_eq_one.mp e
  have eu : π (H.subtype u) = 1 := (QuotientGroup.eq_one_iff _).mpr u.property
  have z : j * (k : ℤ) = 0 := by
    apply injective_zpow_iff_not_isOfFinOrder.mpr nz
    have a := congrArg π ek
    rw [map_pow,map_mul,eu,one_mul,map_zpow,map_one] at a
    dsimp only
    rw [zpow_mul,zpow_natCast,zpow_zero]
    exact a
  have jz := (mul_eq_zero.mp z).resolve_right (by omega)
  rw [jz,zpow_zero,mul_one] at ek ⊢
  exact congrArg Subtype.val (tf _ (le hu)
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,Subtype.ext ek⟩))

theorem Polycyclic.tf (p : Polycyclic G) : HasTF G := by
  induction p with
  | trivial G => exact ⟨⊤,inferInstance,fun _ _ _ => Subsingleton.elim ..⟩
  | @step G _ H n c p ih =>
    by_cases f : Finite (G ⧸ H)
    · have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
      exact ih.extend H
    have : Infinite (G ⧸ H) := not_finite_iff_infinite.mp f
    have := p.fg
    obtain ⟨q,hq⟩ := isCyclic_iff_exists_zpowers_eq_top.mp c
    obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective H q
    exact cyclic_extension H t hq ih

theorem VirtuallyPolycyclic.tf (p : VirtuallyPolycyclic G) : HasTF G := by
  obtain ⟨H,fi,h⟩ := p
  exact h.tf.extend H

theorem Embed.works_poly (dim : CJMST) [Countable G] (p : VirtuallyPolycyclic G)
    {L : Type} [Group L] [Countable L] (lf : LocallyFiniteGroup L) : Works G L := by
  obtain ⟨U,fi,tf⟩ := p.tf
  apply works lf U
  intro K fg
  have a := (p.subgroup _ U.subtype_injective).subgroup _ K.subtype_injective
  refine ⟨⊥,inferInstance,inferInstance,Or.inr ?_,
    dim _ (a.image _ (QuotientGroup.mk'_surjective _))⟩
  intro g h
  obtain ⟨k,hk,ek⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have e : (g.val.val)^k = 1 := congrArg (fun y : K => y.val.val) ek
  exact Subtype.ext (Subtype.ext (tf _ g.val.property
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,hk,e⟩)))

theorem Embed.poly_agreement (dim : CJMST) [Countable G] (p : VirtuallyPolycyclic G)
    {L X : Type} [Group L] [Countable L] [TopologicalSpace X] [T2Space X]
    [ZeroDimensionalSpace X] [SecondCountableTopology X]
    [MulAction (G × L) X] [ContinuousConstSMul (G × L) X]
    (lf : LocallyFiniteGroup L) : Agreement (G × L) X := by
  have := p.countable
  apply product_agreement p.localize.rigid (Set.to_countable _)
  intro H
  exact works_poly dim ((p.subgroup _ (Norm H).subtype_injective).image _
    (QuotientGroup.mk'_surjective _)) lf

end Paper9
