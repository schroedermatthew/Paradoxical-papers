import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.GroupTheory.Finiteness

/-! §6.1. An additive subgroup of a finite-dimensional rational space
has finite quotient modulo m for each positive m. No finite generation
is needed. Arbitrary finite lists of inequivalent elements already
give inequivalent elements in the subgroup they generate. -/

open Module
noncomputable section
namespace Paper8.Abelian
variable {W : Type} [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]

theorem quotient_finite (M : AddSubgroup W) {m : ℕ} (hm : 0 < m) :
    Finite (M ⧸ (nsmulAddMonoidHom (α := M) m).range) := by
  classical
  let N := (nsmulAddMonoidHom (α := M) m).range
  let Q := M ⧸ N
  by_contra hn
  let : Infinite Q := ⟨hn⟩
  let n := m ^ finrank ℚ W + 1
  let q (i : Fin n) : Q := Infinite.natEmbedding Q i.val
  choose f hf using fun i => QuotientAddGroup.mk'_surjective N (q i)
  let U := AddSubgroup.closure (Set.range f)
  let : IsAddFG U := AddSubgroup.isAddFG_iff_finite.mpr ⟨_,Set.finite_range _,rfl⟩
  let : Module.Finite ℤ U := Module.Finite.iff_addGroup_fg.mpr inferInstance
  let : HasUniqueDiv W := .of_isTorsionFree ℚ W
  let : Module.IsTorsionFree ℤ U := by infer_instance
  have rank : finrank ℤ U ≤ finrank ℚ W := by
    have h := (M.subtype.comp U.subtype).toIntLinearMap.rank_le_of_injective
      (M.subtype_injective.comp U.subtype_injective)
    rw [← IsFractionRing.rank_right_eq ℤ ℚ W,← finrank_eq_rank,← finrank_eq_rank] at h
    exact_mod_cast h
  let K := (nsmulAddMonoidHom (α := U) m).range
  have card : Nat.card (U ⧸ K) = m ^ finrank ℤ U :=
    K.index_eq_card.symm.trans (AddSubgroup.index_range_nsmul U m)
  let : Finite (U ⧸ K) := Nat.finite_of_card_ne_zero (card ▸ (pow_ne_zero _ hm.ne'))
  let f' (i : Fin n) : U := ⟨f i,AddSubgroup.subset_closure (Set.mem_range_self i)⟩
  let p (i : Fin n) := QuotientAddGroup.mk' K (f' i)
  have inj : Function.Injective p := by
    intro i j hij
    apply Fin.ext
    apply (Infinite.natEmbedding Q).injective
    change q i = q j
    rw [← hf,← hf]
    apply QuotientAddGroup.eq.mpr
    obtain ⟨x,hx⟩ := QuotientAddGroup.eq.mp hij
    exact ⟨x.val,congrArg Subtype.val hx⟩
  have bound := Nat.card_le_card_of_injective p inj
  rw [card,Nat.card_fin] at bound
  exact Nat.not_succ_le_self _ (bound.trans (Nat.pow_le_pow_right hm rank))

end Paper8.Abelian
