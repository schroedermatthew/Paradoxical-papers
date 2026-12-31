import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Group
import Paper8.TowerDefs
import Paper8.LabelsDefs

/-! Section 4.1. Build many moves into a target while keeping their
pairwise differences in a prescribed finite union of right cosets. -/

open Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper8

/-- Theorem A(b). The last set is the intersection of the conjugates
s⁻¹ H s as s runs through the test set S. -/
def SubgroupTowers (G : Type) [Group G] : Prop :=
  ∀ S : Finset G, S.Nonempty → ∃ (H : Subgroup G) (p : ℕ), 0 < p ∧ Towers H p ∧
    {x : G | ∀ s ∈ S, s * x * s⁻¹ ∈ H}.Infinite

namespace SubgroupCase

variable {G X : Type} [Group G]

theorem pack (F : Finset G) {R : Set G} (hR : R.Infinite) (n : ℕ) :
    ∃ t : Fin n → G, (∀ i, t i ∈ R) ∧
      ∀ (i j : Fin n) (e f : F), e.val * t i = f.val * t j → i = j := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨t, ht, sep⟩ := ih
    let bad (s : F × F × Fin n) := s.1.val⁻¹ * (s.2.1.val * t s.2.2)
    obtain ⟨a, ha, hav⟩ := hR.exists_notMem_finite (Set.finite_range bad)
    have ne (e f : F) (i : Fin n) : e.val * a ≠ f.val * t i := by
      intro h
      exact hav ⟨(e,f,i), inv_mul_eq_iff_eq_mul.mpr h.symm⟩
    refine ⟨Fin.cons a t, Fin.cases ha ht, ?_⟩
    intro i j e f h
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · exact (ne e f _ h).elim
    · exact (ne f e _ h.symm).elim
    · exact congrArg Fin.succ (sep _ _ e f h)

/-- A choice of D = FT with |T| greater than p |S|, for S = F⁻¹ F. -/
theorem moves [MulAction G X] [Nonempty X] (h : SubgroupTowers G)
    {F : Finset G} {C : Set X} (hf : ReturnCover F C) :
    ∃ (H : Subgroup G) (p : ℕ) (S D : Finset G), 0 < p ∧ Towers H p ∧
      (∀ x : X, p * S.card < (D.filter (fun d => d • x ∈ C)).card) ∧
      ∀ z ∈ D⁻¹ * D, ∃ (a : H) (s : S), z = a.val * s.val := by
  let S := F⁻¹ * F
  have h1 : 1 ∈ S := by
    obtain ⟨f,hf'⟩ := hf.nonempty
    exact mem_mul.mpr ⟨_,mem_inv.mpr ⟨f,hf',rfl⟩,f,hf',inv_mul_cancel _⟩
  obtain ⟨H,p,hp,tower,hinf⟩ := h S ⟨1,h1⟩
  let n := p * S.card + 1
  obtain ⟨t,ht,sep⟩ := pack F hinf n
  let make (k : F × Fin n) := k.1.val * t k.2
  let D := univ.image make
  refine ⟨H,p,S,D,hp,tower,?_,?_⟩
  · intro x
    choose f hm hx using fun i => hf (t i • x)
    let d (i : Fin n) : {d // d ∈ D.filter (fun d => d • x ∈ C)} :=
      ⟨f i * t i,mem_filter.mpr ⟨mem_image_of_mem make (mem_univ (⟨f i,hm i⟩,i)),
        by rw [mul_smul]; exact hx i⟩⟩
    have hi : Function.Injective d := fun i j he =>
      sep i j ⟨f i,hm i⟩ ⟨f j,hm j⟩ (congrArg Subtype.val he)
    have hn := Fintype.card_le_of_injective d hi
    rw [Fintype.card_fin, Fintype.card_coe] at hn
    exact Nat.lt_of_succ_le hn
  · intro z hz
    obtain ⟨e,he,f,hf',rfl⟩ := mem_mul.mp hz
    obtain ⟨g,hg,rfl⟩ := mem_inv.mp he
    obtain ⟨⟨a,i⟩,_,rfl⟩ := mem_image.mp hg
    obtain ⟨⟨b,j⟩,_,rfl⟩ := mem_image.mp hf'
    let s := a.val⁻¹ * b.val
    have hs : s ∈ S := mem_mul.mpr ⟨_,mem_inv.mpr ⟨_,a.property,rfl⟩,_,b.property,rfl⟩
    have hi : t i ∈ H := by simpa using ht i 1 h1
    refine ⟨⟨_,H.mul_mem (H.inv_mem hi) (ht j s hs)⟩,⟨s,hs⟩,?_⟩
    change (a.val * t i)⁻¹ * (b.val * t j) = (t i)⁻¹ * (s * t j * s⁻¹) * s
    unfold s
    group

end SubgroupCase
end Paper8
