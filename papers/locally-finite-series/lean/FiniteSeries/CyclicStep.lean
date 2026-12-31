import FiniteSeries.Virtual
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-! # §3.1. Finite generation passes through a cyclic or finite extension -/

noncomputable section
namespace FiniteSeries.Growth
open Set Subgroup
open scoped Pointwise Classical
variable {G : Type} [Group G]

/-- All subgroups of this subgroup have finite generating sets. -/
def Small (H : Subgroup G) := ∀ B : Subgroup G, B ≤ H → Group.FG B

theorem extend {H : Subgroup G} (small : Small H) {B : Subgroup G}
    {P : Type} [Group P] (f : B →* P) (kill : ∀ x : B, f x = 1 → x.val ∈ H)
    (finite : Group.FG f.range) : Group.FG B := by
  let J := f.ker.map B.subtype
  have s : J ≤ H := by
    rintro _ ⟨x,h,rfl⟩
    exact kill x h
  have g : Group.FG (f.ker.map B.subtype) := small J s
  have k : Group.FG f.ker := (isMulFG_congr (f.ker.equivMapOfInjective B.subtype
    B.subtype_injective)).mpr g
  exact IsMulFG.of_ker_le f le_rfl

theorem cyclic_step {H : Subgroup G} (small : Small H)
    (a : G) (m : a ∈ normalizer H) : Small (zpowers a ⊔ H) := by
  let T := zpowers a ⊔ H
  have n : T ≤ normalizer H := sup_le (zpowers_le.mpr m) le_normalizer
  let K := H.subgroupOf T
  have : K.Normal := normal_subgroupOf_of_le_normalizer n
  let f := QuotientGroup.mk' K
  let t : T := ⟨a,(show zpowers a ≤ T from le_sup_left) (mem_zpowers a)⟩
  let D := (zpowers (f t)).comap f
  have c : T ≤ D.map T.subtype := by
    apply sup_le
    · exact zpowers_le.mpr ⟨t,mem_zpowers (f t),rfl⟩
    intro x hx
    let y : T := ⟨x,(show H ≤ T from le_sup_right) hx⟩
    have e : f y = 1 := (QuotientGroup.eq_one_iff y).mpr hx
    exact ⟨y,show f y ∈ zpowers _ by rw [e];exact one_mem _,rfl⟩
  intro B b
  let p := f.comp (Subgroup.inclusion b)
  apply extend small p
  · exact fun x e => (QuotientGroup.eq_one_iff (Subgroup.inclusion b x)).mp e
  have l : p.range ≤ zpowers (f t) := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,h,e⟩ := c (b x.property)
    have q : Subgroup.inclusion b x = y := Subtype.ext e.symm
    change f (Subgroup.inclusion b x) ∈ _
    rw [q]
    exact h
  have := Subgroup.isCyclic_of_le l
  obtain ⟨x,e⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq _).mp this
  rw [← e]
  infer_instance

theorem finite_step (P : Subgroup G) [P.FiniteIndex] (small : Small P) : Small (⊤ : Subgroup G) := by
  intro B _
  let f := (QuotientGroup.mk' P.normalCore).comp B.subtype
  exact extend small f (fun x e => P.normalCore_le ((QuotientGroup.eq_one_iff _).mp e))
    inferInstance

end FiniteSeries.Growth
