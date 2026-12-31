import Mathlib.GroupTheory.Nilpotent
import Mathlib.Order.Zorn
import Mathlib.Data.Finset.Insert

/-! Theorem A(d). A group is hypercentral if every nontrivial quotient
has nontrivial center. We use this criterion inside the kernel. Each
central step commutes with ambient conjugation. A maximality argument
handles limit stages, with no bound on the cardinality of the kernel. -/

open Finset
open scoped commutatorElement
namespace Paper8

/-- The nontrivial-center criterion for hypercentrality, written without
choosing representatives in quotient groups. -/
def Hypercentral (K : Type) [Group K] : Prop :=
  ∀ M : Subgroup K, M.Normal → M < ⊤ → ∃ x ∉ M, ∀ y : K, ⁅x,y⁆ ∈ M

variable {G : Type} [Group G]

namespace Hypercentral

theorem central_step (N : Subgroup G) [N.Normal] (h : Hypercentral N)
    (M : Subgroup G) [M.Normal] (hlt : M < N) :
    ∃ B : Subgroup G, B.Normal ∧ M < B ∧ B ≤ N ∧
      ∀ x ∈ B, ∀ y ∈ N, ⁅x,y⁆ ∈ M := by
  let q := QuotientGroup.mk' M
  let C := Subgroup.centralizer (N.map q : Set (G ⧸ M))
  let B := N ⊓ C.comap q
  have ker : q.ker = M := QuotientGroup.ker_mk' _
  have spec (x : G) : x ∈ C.comap q ↔ ∀ y ∈ N, ⁅x,y⁆ ∈ M := by
    rw [Subgroup.mem_comap,Subgroup.mem_centralizer_iff]
    constructor
    · intro hx y hy
      have he : q ⁅x,y⁆ = 1 := by
        rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
        exact (hx _ (Subgroup.mem_map.mpr ⟨_,hy,rfl⟩)).symm
      exact show ⁅x,y⁆ ∈ M from ker ▸ (show ⁅x,y⁆ ∈ q.ker from he)
    · rintro hx _ ⟨y,hy,rfl⟩
      symm
      rw [← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement]
      exact show ⁅x,y⁆ ∈ q.ker from ker.symm ▸ hx y hy
  have le : M ≤ B := fun x hx =>
    ⟨hlt.le hx,(spec x).mpr (fun y hy => Subgroup.commutator_le.mp
      (Subgroup.commutator_le_left M N) _ hx _ hy)⟩
  have proper : M.comap N.subtype < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro eq
    apply hlt.not_ge
    intro x hx
    exact show (⟨x,hx⟩ : N) ∈ M.comap N.subtype from eq.symm ▸ Subgroup.mem_top _
  obtain ⟨x,hx,hc⟩ := h _ (inferInstance : (M.comap N.subtype).Normal) proper
  have xb : x.val ∈ B := ⟨x.property,(spec _).mpr fun y hy => hc ⟨y,hy⟩⟩
  refine ⟨B,?_,lt_of_le_not_ge le (fun e => hx (e xb)),inf_le_left,
    fun x hx => (spec x).mp hx.2⟩
  unfold B C q
  infer_instance

theorem finite_in_chain {c : Set (Subgroup G)} (hc : IsChain (· ≤ ·) c)
    (hne : c.Nonempty) (T : Finset G) (ht : ∀ t ∈ T, t ∈ sSup c) :
    ∃ M ∈ c, ∀ t ∈ T, t ∈ M := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨M,hm⟩ := hne
    exact ⟨M,hm,by simp⟩
  | @insert x T _ ih =>
    obtain ⟨M,hm,hM⟩ := ih (fun t h => ht _ (mem_insert_of_mem h))
    obtain ⟨B,hb,hx⟩ := (Subgroup.mem_sSup_of_directedOn hne hc.directedOn).mp
      (ht x (mem_insert_self _ _))
    obtain ⟨D,hd,md,bd⟩ := hc.directedOn M hm B hb
    refine ⟨D,hd,fun t h => ?_⟩
    rcases mem_insert.mp h with rfl|h
    · exact bd hx
    · exact md (hM t h)

end Hypercentral

theorem hypercentral_chain (N : Subgroup G) [N.Normal] (h : Hypercentral N)
    (P : Subgroup G → Prop) (base : P ⊥)
    (step : ∀ (M B : Subgroup G) [_n : M.Normal] [B.Normal],
      M ≤ B → B ≤ N → (∀ x ∈ B, ∀ y ∈ N, ⁅x,y⁆ ∈ M) → P M → P B)
    (lim : ∀ (B : Subgroup G) [B.Normal], B ≤ N →
      (∀ T : Finset G, (∀ t ∈ T, t ∈ B) →
        ∃ M : Subgroup G, M.Normal ∧ M ≤ N ∧ P M ∧ ∀ t ∈ T, t ∈ M) → P B) : P N := by
  let C := {M : Subgroup G | M.Normal ∧ M ≤ N ∧ P M}
  have upper : ∀ c ⊆ C, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ C, ∀ z ∈ c, z ≤ ub := by
    intro c sub hc y hy
    have norm : (sSup c).Normal := Subgroup.sSup_normal c (fun _ h => (sub h).1)
    have le : sSup c ≤ N := sSup_le (fun _ h => (sub h).2.1)
    refine ⟨sSup c,⟨norm,le,lim _ le ?_⟩,fun z hz => le_sSup hz⟩
    intro T ht
    obtain ⟨M,hm,hM⟩ := Hypercentral.finite_in_chain hc ⟨y,hy⟩ T ht
    exact ⟨M,(sub hm).1,(sub hm).2.1,(sub hm).2.2,hM⟩
  obtain ⟨M,_,⟨nm,le,hM⟩,max⟩ := zorn_le_nonempty₀ C upper ⊥ ⟨inferInstance,bot_le,base⟩
  rcases le.eq_or_lt with rfl|hlt
  · exact hM
  obtain ⟨B,nb,mb,bn,comm⟩ := Hypercentral.central_step N h M hlt
  have hB := step M B mb.le bn comm hM
  exact (mb.not_ge (max ⟨nb,bn,hB⟩ mb.le)).elim

end Paper8
