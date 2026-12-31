import Paper9.EmbedIndex
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Polycyclic groups, by induction on a finite subnormal series
with cyclic factors. We record subgroup and quotient inheritance
and the Noetherian property. -/

open Finset
open scoped Classical
namespace Paper9

inductive Polycyclic : (G : Type) → [Group G] → Prop
  | trivial (G : Type) [Group G] [Subsingleton G] : Polycyclic G
  | step {G : Type} [Group G] (N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
      (ih : Polycyclic N) : Polycyclic G

def VirtuallyPolycyclic (G : Type) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ Polycyclic H

def LocallyVirtuallyPolycyclic (G : Type) [Group G] : Prop :=
  ∀ H : Subgroup G, IsMulFG H → VirtuallyPolycyclic H

namespace Polycyclic
variable {G K : Type} [Group G] [Group K]

theorem subgroup (p : Polycyclic G) (f : K →* G) (h : Function.Injective f) : Polycyclic K := by
  induction p generalizing K with
  | trivial G =>
    have : Subsingleton K := h.subsingleton
    exact .trivial K
  | @step G _ N n c q ih =>
    let H := N.comap f
    have : H.Normal := n.comap f
    let φ := QuotientGroup.map H N f le_rfl
    have inj : Function.Injective φ := by
      intro x y e
      obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective H x
      obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective H y
      change (f a : G ⧸ N) = (f b : G ⧸ N) at e
      have m := QuotientGroup.eq.mp e
      rw [← map_inv,← map_mul] at m
      exact QuotientGroup.eq.mpr (show a⁻¹*b ∈ H from m)
    have : IsCyclic (K ⧸ H) := isCyclic_of_injective φ inj
    let r : H →* N := (f.comp H.subtype).codRestrict N fun x => x.property
    exact .step H (ih r fun a b e => Subtype.ext (h (congrArg Subtype.val e)))

theorem image (p : Polycyclic G) (f : G →* K) (h : Function.Surjective f) : Polycyclic K := by
  induction p generalizing K with
  | trivial G =>
    have : Subsingleton K := h.subsingleton
    exact .trivial K
  | @step G _ N n c q ih =>
    have : (N.map f).Normal := n.map f h
    have : IsCyclic (K ⧸ N.map f) := isCyclic_of_surjective
      (QuotientGroup.map N (N.map f) f (Subgroup.le_comap_map _ _))
      (QuotientGroup.map_surjective_of_surjective _ _ _ (QuotientGroup.mk_surjective.comp h) _)
    exact .step (N.map f) (ih _ (f.subgroupMap_surjective N))

theorem fg (p : Polycyclic G) : IsMulFG G := by
  induction p with
  | trivial G => infer_instance
  | @step G _ N n c q ih =>
    have : IsMulFG (G ⧸ N) := by
      obtain ⟨g,hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp c
      exact Group.isMulFG_iff.mpr ⟨{g},by rw [coe_singleton,← Subgroup.zpowers_eq_closure,hg]⟩
    exact IsMulFG.of_subgroup_quotient N

end Polycyclic

namespace VirtuallyPolycyclic
variable {G K : Type} [Group G] [Group K]

theorem subgroup (p : VirtuallyPolycyclic G) (f : K →* G) (h : Function.Injective f) :
    VirtuallyPolycyclic K := by
  obtain ⟨N,i,q⟩ := p
  let H := N.comap f
  let r : H →* N := (f.comp H.subtype).codRestrict N fun x => x.property
  exact ⟨H,inferInstance,q.subgroup r fun a b e => Subtype.ext (h (congrArg Subtype.val e))⟩

theorem image (p : VirtuallyPolycyclic G) (f : G →* K) (h : Function.Surjective f) :
    VirtuallyPolycyclic K := by
  obtain ⟨N,i,q⟩ := p
  exact ⟨N.map f,Subgroup.FiniteIndex.map_of_surjective N h,q.image _ (f.subgroupMap_surjective N)⟩

theorem localize (p : VirtuallyPolycyclic G) : LocallyVirtuallyPolycyclic G :=
  fun H _ => p.subgroup _ H.subtype_injective

theorem fg (p : VirtuallyPolycyclic G) : IsMulFG G := by
  obtain ⟨N,i,q⟩ := p
  have : IsMulFG N := q.fg
  obtain ⟨S,hs⟩ := Subgroup.exists_of_isMulFG N
  obtain ⟨R,_,r⟩ := Embed.representatives N
  refine Group.isMulFG_iff.mpr ⟨S ∪ R,(Subgroup.eq_top_iff' _).mpr fun g => ?_⟩
  obtain ⟨u,hu,v,rfl⟩ := r g
  have a : N ≤ Subgroup.closure (↑(S ∪ R) : Set G) := by
    rw [← hs]
    exact Subgroup.closure_mono fun _ h => mem_union_left _ h
  exact Subgroup.mul_mem _ (a v.property) (Subgroup.subset_closure (mem_union_right _ hu))

theorem all_fg (p : VirtuallyPolycyclic G) (H : Subgroup G) : IsMulFG H :=
  (p.subgroup _ H.subtype_injective).fg

theorem countable [Countable G] (p : VirtuallyPolycyclic G) : Countable (Subgroup G) := by
  apply Function.Surjective.countable (f := fun S : Finset G => Subgroup.closure (↑S : Set G))
  intro H
  have := p.all_fg H
  exact Subgroup.exists_of_isMulFG H

end VirtuallyPolycyclic
end Paper9
