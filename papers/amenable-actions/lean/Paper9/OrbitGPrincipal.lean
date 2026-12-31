import Paper9.OrbitGSeries
import Mathlib.GroupTheory.Schreier

/-! The normal subgroup used in Theorem G(b). We check finite
relative index simultaneously in every finitely generated subgroup. -/

open Set
open scoped Classical
noncomputable section
namespace Paper9.OrbitG

variable {G K P L : Type} [Group G] [Group K] [Group P] [Group L]

theorem fg_image (f : G →* K) (D : Subgroup G) [IsMulFG D] : IsMulFG (D.map f) :=
  IsMulFG.of_surjective _ (f.subgroupMap_surjective D)

theorem index_subtype (D : Subgroup G) [D.FiniteIndex]
    (M : Subgroup D) [M.FiniteIndex] : (M.map D.subtype).FiniteIndex := by
  constructor
  rw [Subgroup.index_map_subtype]
  exact Nat.mul_ne_zero M.index_ne_zero D.index_ne_zero

theorem extend_poly (D : Subgroup G) [D.FiniteIndex] (p : VirtuallyPolycyclic D) :
    VirtuallyPolycyclic G := by
  obtain ⟨M,i,q⟩ := p
  exact ⟨_,index_subtype D M,q.image _ (D.subtype.subgroupMap_surjective M)⟩

def LocalIndex (M : Subgroup G) := ∀ D : Subgroup G, IsMulFG D → M.IsFiniteRelIndex D

theorem LocalIndex.local_poly {M : Subgroup G} (i : LocalIndex M)
    (p : VirtuallyPolycyclic M) : LocallyVirtuallyPolycyclic G := by
  intro D fg
  have := i D fg
  let j : M.subgroupOf D →* M :=
    (D.subtype.comp (M.subgroupOf D).subtype).codRestrict M fun u => u.property
  exact extend_poly _ (p.subgroup j fun x y h => Subtype.ext (Subtype.ext (congrArg M.subtype h)))

theorem local_ker (H : Subgroup G) [H.FiniteIndex] (f : H →* L) (lf : LocallyFiniteGroup L) :
    LocalIndex (f.ker.map H.subtype) := by
  intro D fg
  let A := H.subgroupOf D
  have : IsMulFG A := A.fg_of_index_ne_zero
  let j : A →* H := (D.subtype.comp A.subtype).codRestrict H fun u => u.property
  let r := f.comp j
  have : IsMulFG r.range := IsMulFG.of_surjective _ r.rangeRestrict_surjective
  obtain ⟨T,e⟩ := Subgroup.exists_of_isMulFG r.range
  have : Finite r.range := by rw [← e]; exact (lf T).to_subtype
  have := index_subtype A r.ker
  apply Subgroup.isFiniteRelIndex_iff_finiteIndex.mpr
  apply Subgroup.finiteIndex_of_le (H := r.ker.map A.subtype)
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨j u,hu,rfl⟩

theorem core_index (H : Subgroup G) [H.FiniteIndex] (M : Subgroup H) [M.Normal]
    (i : LocalIndex (M.map H.subtype)) : LocalIndex (M.map H.subtype).normalCore := by
  intro D fg
  let B := M.map H.subtype
  let R (g : G) := B.comap ((MulAut.conj g).toMonoidHom.comp D.subtype)
  have rindex (g : G) : (R g).FiniteIndex := by
    have h := i _ (fg_image (MulAut.conj g).toMonoidHom D)
    exact Subgroup.isFiniteRelIndex_iff_finiteIndex.mp
      (Subgroup.isFiniteRelIndex_comap_iff.mpr h)
  obtain ⟨T,_,rep⟩ := Embed.representatives H
  have := Subgroup.finiteIndex_iInf' (s := T) R (fun g _ => rindex g)
  apply Subgroup.isFiniteRelIndex_iff_finiteIndex.mpr
  apply Subgroup.finiteIndex_of_le (H := ⨅ g ∈ T, R g)
  intro x hx g
  obtain ⟨t,ht,h,rfl⟩ := rep g
  have le : (⨅ g ∈ T, R g) ≤ R t := iInf_le_of_le t (iInf_le _ ht)
  obtain ⟨y,hy,e⟩ := (show t*x.val*t⁻¹ ∈ B from le hx)
  refine ⟨_,Subgroup.Normal.conj_mem _ hy h,?_⟩
  change h.val * H.subtype y * h.val⁻¹ = _
  rw [e]
  group
  rfl

def Simulates (M : Subgroup G) (J : Subgroup G) (T : Subgroup J) :=
  ∀ g : J, ∃ d ∈ T, ∀ x ∈ M, g.val*x*g.val⁻¹ = d.val*x*d.val⁻¹

theorem product_ker (H : Subgroup G) (e : (P × L) ≃* H) (p : VirtuallyPolycyclic P) :
    VirtuallyPolycyclic (((MonoidHom.snd P L).comp e.symm.toMonoidHom).ker.map H.subtype) := by
  let f := (MonoidHom.snd P L).comp e.symm.toMonoidHom
  let k := (MonoidHom.fst P L).comp e.symm.toMonoidHom
  have h : Function.Injective (k.comp f.ker.subtype) := by
    intro a b eq
    apply Subtype.ext
    exact e.symm.injective (Prod.ext eq ((show f a = 1 from a.property).trans
      (Eq.symm (show f b = 1 from b.property))))
  exact (p.subgroup _ h).image _ (H.subtype.subgroupMap_surjective _)

theorem product_commute (H : Subgroup G) (e : (P × L) ≃* H)
    {g h : H} (eq : (e.symm g).1 = (e.symm h).1) {x : H} (hx : (e.symm x).2 = 1) :
    g.val * x.val * g.val⁻¹ = h.val * x.val * h.val⁻¹ := by
  change H.subtype (g*x*g⁻¹) = H.subtype (h*x*h⁻¹)
  apply congrArg H.subtype
  apply e.symm.injective
  simp [Prod.ext_iff,eq,hx]

end Paper9.OrbitG
