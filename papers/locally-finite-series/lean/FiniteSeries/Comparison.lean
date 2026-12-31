import FiniteSeries.Rational
import FiniteSeries.Printed

/-! # §5.2. Solvable kernels and the rational derived-factor comparison -/

noncomputable section
namespace FiniteSeries.Rational
open Set Subgroup
open scoped Classical
variable {G Q : Type} [Group G] [Group Q]

theorem torsion_of_local {π : G →* Q} (loc : LocallyFinite π) (x : G) (h : π x = 1) :
    IsOfFinOrder x := by
  let H := Subgroup.closure ({x} : Set G)
  let := (loc {x} (Set.finite_singleton x) (Set.singleton_subset_iff.mpr h)).fintype
  let y : H := ⟨x,Subgroup.subset_closure (Set.mem_singleton _)⟩
  obtain ⟨n,p,e⟩ := (isOfFinOrder_of_finite y).exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,p,congrArg Subtype.val e⟩

theorem pull_order {B : Type} [Group B] {g : B →* G}
    (inj : Function.Injective g) (x : B) (h : IsOfFinOrder (g x)) : IsOfFinOrder x := by
  obtain ⟨n,p,e⟩ := h.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,p,inj (by rw [map_pow,e,map_one])⟩

/-- Every finitely generated subgroup has a finite-index solvable subgroup
whose rationalized derived factors have finite dimension. -/
theorem comparison {π : G →* Q} (loc : LocallyFinite π)
    (vn : LocalVN Q) [Group.IsSolvable π.ker] (B : Subgroup G) (fg : Group.FG B) :
    ∃ J : Subgroup B, J.FiniteIndex ∧ Group.IsSolvable J ∧
      ∀ i, FiniteDimensional ℚ (Space (Subgroup.derivedSeries J i)) := by
  let φ := π.comp B.subtype
  obtain ⟨P,nil,index⟩ := Printed.local_vn.mp vn φ.range inferInstance
  let J := P.comap φ.rangeRestrict
  let f : J →* P := (φ.rangeRestrict.comp J.subtype).codRestrict P fun x => x.property
  let g := B.subtype.comp J.subtype
  have inj : Function.Injective g := B.subtype_injective.comp J.subtype_injective
  have kill (x : J) (e : f x = 1) : π (g x) = 1 := congrArg (fun y : P => y.val.val) e
  let k : f.ker →* π.ker := (g.comp f.ker.subtype).codRestrict π.ker
    (fun x => kill _ x.property)
  have hk : Function.Injective k := fun _ _ e => Subtype.ext (inj (congrArg (fun z : π.ker => z.val) e))
  have sol : Group.IsSolvable f.ker := Group.isSolvable_of_isSolvable_injective hk
  refine ⟨J,inferInstance,Group.isSolvable_of_ker_le_range f.ker.subtype f
    (by rw [Subgroup.range_subtype]),?_⟩
  intro i
  let H := Subgroup.derivedSeries J i
  apply finite_rank (f.comp H.subtype) (Growth.nil_subgroups _)
  intro x h
  exact pull_order (g := g.comp H.subtype) (inj.comp H.subtype_injective) _
    (torsion_of_local loc _ (kill _ h))

theorem quotient_comparison (N : Subgroup G) [N.Normal] [Group.IsSolvable N]
    (lf : ∀ S : Set G, S.Finite → S ⊆ N → (↑(Subgroup.closure S) : Set G).Finite)
    (vn : ∀ H : Subgroup (G ⧸ N), Group.FG H → Group.IsVirtuallyNilpotent H)
    (B : Subgroup G) (fg : Group.FG B) :
    ∃ J : Subgroup B, J.FiniteIndex ∧ Group.IsSolvable J ∧
      ∀ i, FiniteDimensional ℚ (Space (Subgroup.derivedSeries J i)) := by
  have : Group.IsSolvable (QuotientGroup.mk' N).ker := by
    rw [QuotientGroup.ker_mk'];infer_instance
  exact comparison (Printed.local_ker lf) (Printed.local_vn.mpr vn) B fg

#print axioms quotient_comparison

end FiniteSeries.Rational
