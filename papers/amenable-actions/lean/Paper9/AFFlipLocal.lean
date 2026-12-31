import Paper9.AFFlipSkew

/-! Local finiteness follows by projecting a finitely generated
subgroup to the translations of the first factor. Its kernel
again embeds into an elementary abelian group. -/

open Set
open scoped Classical
noncomputable section
namespace Paper9.AFFlip

theorem finite_image {H I : Type} [Group H] [IsMulFG H] (f : H →* (I → K)) :
    Finite f.range := by
  have : IsMulFG f.range := IsMulFG.of_surjective _ f.rangeRestrict_surjective
  apply CommGroup.finite_of_fg_isMulTorsion
  intro x
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨Fintype.card K,Fintype.card_pos,Subtype.ext ?_⟩
  rw [Subgroup.coe_pow]
  funext i
  rw [Pi.pow_apply]
  exact pow_card_eq_one

theorem finite_stage {H : Type} [Group H] [IsMulFG H] (f : H →* Skew)
    (inj : Function.Injective f) : Finite H := by
  let q := Skew.proj.comp f
  have : Finite q.range := finite_image q
  have : IsMulFG q.ker := q.ker.fg_of_index_ne_zero
  have e (x : q.ker) : (f x.val).shift = 1 := x.property
  let v : q.ker →* (A → ℕ → K) := {
    toFun x := (f x.val).mask
    map_one' := by simp; rfl
    map_mul' := by
      intro x y
      funext a
      rw [Subgroup.coe_mul,map_mul,Skew.mask_mul,e,one_mul]
      rfl
  }
  let w : q.ker →* (A × ℕ → K) := {
    toFun x i := v x i.1 i.2
    map_one' := by funext i; rw [map_one]; rfl
    map_mul' := by intro x y; funext i; rw [map_mul]; rfl
  }

  have : Finite w.range := finite_image w
  have : Finite q.ker := by
    apply Finite.of_injective w.rangeRestrict
    intro a b h
    apply Subtype.ext
    apply inj
    refine Skew.ext ((e a).trans (e b).symm) ?_
    exact funext fun y => funext fun i => congrFun (congrArg w.range.subtype h) (y,i)
  exact Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup (s := q.ker)).symm

theorem locally_finite (H : Subgroup Skew) : LocallyFiniteGroup H := by
  intro S
  let D := Subgroup.closure (S : Set H)
  have : IsMulFG D := Subgroup.isMulFG_iff.mpr ⟨S,rfl⟩
  have : Finite D := finite_stage (H.subtype.comp D.subtype)
    (H.subtype_injective.comp D.subtype_injective)
  exact Set.toFinite (D : Set H)

theorem generated_countable (S : Set Skew) (count : S.Countable) :
    Countable (Subgroup.closure S) := by
  have := count.to_subtype
  let D (F : Finset S) := Subgroup.closure ((F.image Subtype.val : Finset Skew) : Set Skew)
  have fin (F) : (D F : Set Skew).Finite := by
    have : IsMulFG (D F) := Subgroup.isMulFG_iff.mpr ⟨F.image Subtype.val,rfl⟩
    have : Finite (D F) := finite_stage _ (D F).subtype_injective
    exact Set.toFinite _
  have mono : Monotone D := fun _ _ e => Subgroup.closure_mono (Finset.image_subset_image e)
  apply Set.Countable.to_subtype
  apply (countable_iUnion (fun F => (fin F).countable)).mono
  intro x hx
  apply mem_iUnion.mpr
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    exact ⟨{⟨x,hx⟩},Subgroup.subset_closure (Finset.mem_image.mpr
      ⟨⟨x,hx⟩,Finset.mem_singleton_self _,rfl⟩)⟩
  | one => exact ⟨∅,(D ∅).one_mem⟩
  | mul x y hx hy a b =>
    obtain ⟨F,i⟩ := a
    obtain ⟨T,j⟩ := b
    exact ⟨F ∪ T,(D _).mul_mem (mono Finset.subset_union_left i) (mono Finset.subset_union_right j)⟩
  | inv x hx ih =>
    obtain ⟨F,i⟩ := ih
    exact ⟨F,(D F).inv_mem i⟩

end Paper9.AFFlip
