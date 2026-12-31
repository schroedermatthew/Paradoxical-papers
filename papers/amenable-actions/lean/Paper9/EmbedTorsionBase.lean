import Paper9.EmbedPoly

/-! §8.2. Finite-index torsion-free subgroups. For finite-index
U in a finitely generated group, use all maps into the quotient
by the normal core of U to find a characteristic subgroup inside U. -/

open Finset
open scoped Classical
namespace Paper9.Embed

variable {G : Type} [Group G]

def HasTF (G : Type) [Group G] : Prop :=
  ∃ U : Subgroup G, U.FiniteIndex ∧ ∀ g ∈ U, IsOfFinOrder g → g = 1

theorem HasTF.extend (H : Subgroup G) [H.FiniteIndex] (h : HasTF H) : HasTF G := by
  obtain ⟨U,f,tf⟩ := h
  refine ⟨U.map H.subtype,?_,?_⟩
  · refine ⟨?_⟩
    rw [Subgroup.index_map_subtype]
    exact Nat.mul_ne_zero U.index_ne_zero H.index_ne_zero
  intro g hg ht
  obtain ⟨u,hu,rfl⟩ := hg
  obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_pow_eq_one.mp ht
  exact congrArg Subtype.val (tf u hu (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,Subtype.ext e⟩))

theorem shrink [IsMulFG G] (U : Subgroup G) [U.FiniteIndex] :
    ∃ C : Subgroup G, C.FiniteIndex ∧ C.Characteristic ∧ C ≤ U := by
  let Q := G ⧸ U.normalCore
  have : Finite Q := inferInstanceAs (Finite (G ⧸ U.normalCore))
  obtain ⟨S,hS⟩ := Group.isMulFG_iff (G := G) |>.mp inferInstance
  have : Finite (G →* Q) := by
    let r := fun (f : G →* Q) (x : ↥S) => f x.val
    exact Finite.of_injective r fun f g he =>
      MonoidHom.eq_of_eqOn_dense hS fun x hx => congrFun he ⟨x,hx⟩
  let C := ⨅ f : G →* Q, f.ker
  refine ⟨C,Subgroup.finiteIndex_iInf (fun f => inferInstance),?_,?_⟩
  · apply Subgroup.characteristic_iff_le_comap.mpr
    intro φ x hx
    apply Subgroup.mem_iInf.mpr
    intro f
    exact Subgroup.mem_iInf.mp hx (f.comp φ.toMonoidHom)
  intro x hx
  have e := Subgroup.mem_iInf.mp hx (QuotientGroup.mk' U.normalCore)
  rw [QuotientGroup.ker_mk'] at e
  exact U.normalCore_le e

theorem char_normal (H : Subgroup G) [H.Normal] (C : Subgroup H) [C.Characteristic] :
    (C.map H.subtype).Normal := by
  constructor
  intro g hg t
  obtain ⟨a,ha,rfl⟩ := hg
  let e : H ≃* H := MulAut.conjNormal t
  exact ⟨e a,Subgroup.characteristic_iff_le_comap.mp inferInstance e ha,rfl⟩

theorem lift_index (H : Subgroup G) [H.Normal] (C : Subgroup H) [C.FiniteIndex]
    (t : G) (gen : Subgroup.zpowers (QuotientGroup.mk' H t) = ⊤) :
    (C.map H.subtype ⊔ Subgroup.zpowers t).FiniteIndex := by
  let B := C.map H.subtype ⊔ Subgroup.zpowers t
  let f := fun q : H ⧸ C => (QuotientGroup.mk q.out.val : G ⧸ B)
  have sur : Function.Surjective f := by
    intro q
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
    have h : (QuotientGroup.mk' H) g ∈ Subgroup.zpowers (QuotientGroup.mk' H t) := by
      rw [gen]; trivial
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp h
    have hg : g * (t ^ i)⁻¹ ∈ H := by
      apply (QuotientGroup.eq_one_iff _).mp
      change QuotientGroup.mk' H (g * (t ^ i)⁻¹) = 1
      rw [map_mul,map_inv,map_zpow,hi,mul_inv_cancel]
    let u : H := ⟨_,hg⟩
    let a := (QuotientGroup.mk u : H ⧸ C)
    have e : a.out⁻¹ * u ∈ C := QuotientGroup.eq.mp (QuotientGroup.out_eq' a)
    have d : a.out.val⁻¹ * u.val ∈ B :=
      (show C.map H.subtype ≤ B from le_sup_left) ⟨_,e,rfl⟩
    have m : t ^ i ∈ B := (show Subgroup.zpowers t ≤ B from le_sup_right)
      (Subgroup.mem_zpowers_iff.mpr ⟨i,rfl⟩)
    refine ⟨a,QuotientGroup.eq.mpr ?_⟩
    simpa only [u,mul_assoc,inv_mul_cancel,mul_one] using B.mul_mem d m
  have : Finite (G ⧸ B) := Finite.of_surjective f sur
  exact Subgroup.finiteIndex_of_finite_quotient

end Paper9.Embed
