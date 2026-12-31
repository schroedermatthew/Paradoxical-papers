import Paper9.EmbedSelect
import Mathlib.GroupTheory.Index

/-! §8.1. Passage from finite-index subgroups. -/

open Filter Topology TopologicalSpace Finset
open scoped Classical Pointwise
noncomputable section
namespace Paper9.Embed
variable {G X : Type} [Group G]

theorem representatives (H : Subgroup G) [H.FiniteIndex] :
    ∃ R : Finset G, R.Nonempty ∧ ∀ g : G, ∃ r ∈ R, ∃ h : H, g = h.val * r := by
  let r := fun q : G ⧸ H => q.out⁻¹
  let R := (Set.finite_range r).toFinset
  have mem (q : G ⧸ H) : r q ∈ R := by
    unfold R
    rw [Set.Finite.mem_toFinset]
    exact Set.mem_range_self q
  refine ⟨R,⟨_,mem (1 : G)⟩,fun g => ?_⟩
  let a := (QuotientGroup.mk g⁻¹ : G ⧸ H)
  have e : g * a.out ∈ H := by
    simpa only [inv_inv] using
      (QuotientGroup.eq (s := H) (a := g⁻¹) (b := a.out)).mp (QuotientGroup.out_eq' a).symm
  exact ⟨_,mem a,⟨_,e⟩,(mul_inv_cancel_right g a.out).symm⟩

variable [TopologicalSpace X] [MulAction G X]

theorem Agreement.finiteIndex [ContinuousConstSMul G X] (H : Subgroup G) [H.FiniteIndex]
    (d : Digits X) (h : Agreement H X) : Agreement G X := by
  obtain ⟨R,ne,hr⟩ := representatives H
  obtain ⟨s,cs,bs,merge⟩ := h
  choose t ct sel using fun n => d.select (fun _ => R)
    (fun _ => Eventually.of_forall fun _ => rfl)
    (fun r x => s n (r • x)) (fun r => (cs n).comp (continuous_const_smul r)) (fun _ => ne)
  refine ⟨t,ct,?_,?_⟩
  · intro n
    obtain ⟨D,hd⟩ := bs n
    refine ⟨D.image Subtype.val * R,fun x => ?_⟩
    obtain ⟨r,h,e⟩ := (sel n x).1
    obtain ⟨u,hu,eu⟩ := hd (r • x)
    exact ⟨u.val*r,mem_mul.mpr ⟨_,mem_image_of_mem _ hu,_,h,rfl⟩,
      by rw [mul_smul]; exact eu.trans e⟩
  have le (x y : X) (g : G) (hg : g • x = y) :
      ∀ᶠ n in atTop, ∀ i, d.code i (t n x) ≤ d.code i (t n y) := by
    have a : ∀ᶠ n in atTop, ∀ r ∈ R, ∃ u ∈ R, s n (u • x) = s n (r • y) := by
      refine R.eventually_all.mpr fun r _ => ?_
      obtain ⟨u,hu,v,e⟩ := hr (r*g)
      have m := merge (u • x) (r • y) ⟨v,by
        rw [MulAction.subgroup_smul_def,← mul_smul,← e,mul_smul,hg]⟩
      exact (eventually_atTop.mpr m).mono fun _ he => ⟨u,hu,he⟩
    filter_upwards [a] with n hn
    intro i
    obtain ⟨r,h,e⟩ := (sel n y).1
    obtain ⟨u,hu,eu⟩ := hn r h
    rw [← eu.trans e]
    exact (sel n x).2 _ hu _
  rintro x y ⟨g,hg⟩
  apply eventually_atTop.mp
  filter_upwards [le x y g hg,le y x g⁻¹ (by rw [← hg,inv_smul_smul])] with n a b
  exact d.sep _ _ fun i => le_antisymm (a i) (b i)

end Paper9.Embed
