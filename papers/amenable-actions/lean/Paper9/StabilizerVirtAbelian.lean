import Paper9.StabilizerBoundary
import Mathlib.GroupTheory.Schreier

/-! §8.5. Virtually abelian groups. Minimality identifies the
intersection of every stabilizer with the normal abelian subgroup
up to conjugacy. We use closed fixed sets in both directions. -/

open Set Filter Topology
open scoped Classical Pointwise
noncomputable section
namespace Paper9.Embed

variable {G X : Type} [Group G]

theorem comm_subgroup (A : Subgroup G) [IsMulCommutative A] :
    ∀ g ∈ A, ∀ h ∈ A, g*h = h*g := by
  intro g hg h hh
  exact congrArg Subtype.val
    (IsMulCommutative.is_comm.comm (⟨g,hg⟩ : A) (⟨h,hh⟩ : A))

theorem local_virtually_abelian (A : Subgroup G) [A.FiniteIndex] [IsMulCommutative A] :
    LocallyVirtuallyPolycyclic G := by
  intro H fg
  let K := A.subgroupOf H
  have : IsMulFG K := K.fg_of_index_ne_zero
  let : CommGroup K := { (inferInstance : Group K) with
    mul_comm := fun x y => Subtype.ext (Subtype.ext
      (comm_subgroup A _ x.property _ y.property)) }
  exact ⟨K,inferInstance,Polycyclic.abelian K⟩

theorem conjugates_finite (A : Subgroup G) [A.FiniteIndex] [IsMulCommutative A]
    (H : Subgroup G) (le : H ≤ A) : (conjugates H).Finite := by
  have fixed (a : G) (ha : a ∈ A) : MulAut.conj a • H = H := by
    have e (g : G) (hg : g ∈ H) : MulAut.conj a g = g := by
      rw [MulAut.conj_apply,comm_subgroup A _ ha _ (le hg),mul_inv_cancel_right]
    change H.map (MulAut.conj a).toMonoidHom = H
    apply le_antisymm
    · rintro _ ⟨g,hg,rfl⟩
      exact (e g hg).symm ▸ hg
    exact fun g hg => ⟨g,hg,e g hg⟩
  obtain ⟨F,_,h⟩ := representatives A
  apply (F.finite_toSet.image (fun g => MulAut.conj g⁻¹ • H)).subset
  rintro _ ⟨g,rfl⟩
  obtain ⟨t,ht,a,e⟩ := h g⁻¹
  refine ⟨t,ht,?_⟩
  have d : g = t⁻¹*a.val⁻¹ := by rw [← mul_inv_rev,← e,inv_inv]
  simp only [d,map_mul,mul_smul,fixed _ (A.inv_mem a.property)]

theorem finite_remainder (A : Subgroup G) [A.FiniteIndex] (H : Subgroup G) :
    ∃ F : Finset G, H = (A ⊓ H) ⊔ Subgroup.closure (↑F : Set G) := by
  obtain ⟨R,_,r⟩ := representatives (A.subgroupOf H)
  refine ⟨R.image Subtype.val,le_antisymm ?_ (sup_le inf_le_right ?_)⟩
  · intro g hg
    obtain ⟨u,hu,v,e⟩ := r ⟨g,hg⟩
    have a : v.val.val ∈ A ⊓ H := ⟨v.property,v.val.property⟩
    have b : u.val ∈ Subgroup.closure (↑(R.image Subtype.val) : Set G) :=
      Subgroup.subset_closure (Finset.mem_image_of_mem _ hu)
    have k : g = v.val.val * u.val := congrArg Subtype.val e
    rw [k]
    exact Subgroup.mul_mem _ ((show A ⊓ H ≤ _ from le_sup_left) a)
      ((show Subgroup.closure (↑(R.image Subtype.val) : Set G) ≤ _ from le_sup_right) b)
  apply (Subgroup.closure_le _).mpr
  intro g hg
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hg
  exact u.property

variable [MetricSpace X] [MulAction G X] [ContinuousConstSMul G X]

theorem conjugate_below (hm : MulAction.IsMinimal G X)
    (A : Subgroup G) [A.Normal] [A.FiniteIndex] [IsMulCommutative A] (x y : X) :
    ∃ g : G, MulAut.conj g • (A ⊓ MulAction.stabilizer G x) ≤ A ⊓ MulAction.stabilizer G y := by
  let H := A ⊓ MulAction.stabilizer G x
  let F := conjugates H
  have c : IsClosed (⋃ K ∈ F, fixedGroup K (X := X)) :=
    (conjugates_finite A H inf_le_left).isClosed_biUnion fun _ _ => fixed_closed _
  have sub : MulAction.orbit G x ⊆ ⋃ K ∈ F, fixedGroup K := by
    rintro _ ⟨g,rfl⟩
    refine mem_iUnion₂.mpr ⟨_,show MulAut.conj g • H ∈ F from mem_range_self g,?_⟩
    change MulAut.conj g • H ≤ MulAction.stabilizer G (g • x)
    rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj]
    exact Subgroup.map_mono (show H ≤ MulAction.stabilizer G x from inf_le_right)
  obtain ⟨K,⟨g,rfl⟩,e⟩ := mem_iUnion₂.mp (c.closure_subset
    (closure_mono sub ((hm.dense_orbit x) y)))
  refine ⟨g,le_inf ?_ e⟩
  rw [Subgroup.smul_inf,Subgroup.Normal.conj_smul_eq_self]
  exact inf_le_left

theorem virtually_abelian_stabilizers [Countable G] [Nonempty X]
    (hm : MulAction.IsMinimal G X) (B : Subgroup G) [B.FiniteIndex] [IsMulCommutative B] :
    (Set.range (MulAction.stabilizer G (α := X))).Countable := by
  let A := B.normalCore
  have : IsMulCommutative A :=
    ⟨⟨fun x y => Subtype.ext (comm_subgroup B _ (B.normalCore_le x.property)
      _ (B.normalCore_le y.property))⟩⟩
  let x := Classical.arbitrary X
  let H (z : X) := A ⊓ MulAction.stabilizer G z
  have eq (y : X) : H y ∈ conjugates (H x) := by
    obtain ⟨g,hg⟩ := conjugate_below hm A x y
    obtain ⟨t,ht⟩ := conjugate_below hm A y x
    refine ⟨g,le_antisymm hg ?_⟩
    apply (Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj t)).mp
    apply ht.trans
    rw [← mul_smul,← map_mul]
    have a : MulAut.conj (t*g) • H x ≤ H x := by
      rw [map_mul,mul_smul]
      exact (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hg).trans ht
    have e : H x ≤ MulAut.conj (t*g) • H x := by
      by_contra no
      have ax : MulAut.conj (t*g) • H x < H x := lt_of_le_not_ge a no
      apply (local_virtually_abelian B).rigid (t*g)⁻¹ (H x)
      rw [map_inv]
      have q : (MulAut.conj (t*g))⁻¹ • (MulAut.conj (t*g) • H x) <
          (MulAut.conj (t*g))⁻¹ • H x :=
        lt_of_le_not_ge (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr ax.le)
          fun i => ax.not_ge (Subgroup.pointwise_smul_le_pointwise_smul_iff.mp i)
      rwa [inv_smul_smul] at q
    exact e
  let C := conjugates (H x)
  have : Finite (↥C) := (conjugates_finite A _ inf_le_left).to_subtype
  let f (z : ↥C × Finset G) := z.1.val ⊔ Subgroup.closure (↑z.2 : Set G)
  refine (Set.countable_range f).mono ?_
  rintro _ ⟨y,rfl⟩
  obtain ⟨F,h⟩ := finite_remainder A (MulAction.stabilizer G y)
  exact ⟨(⟨_,eq y⟩,F),h.symm⟩

end Paper9.Embed
