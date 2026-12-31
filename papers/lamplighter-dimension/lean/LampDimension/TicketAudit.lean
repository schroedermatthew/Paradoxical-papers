import LampDimension.PickList

/-! # Tests with all lamps fixing every point of the height line -/

noncomputable section
open scoped Classical
open Finset LampSpeed.Phase

namespace LampDimension.TicketAudit
open Bernoulli Routes

local instance : MulAction W ℤ where
  smul g x := g.height + x
  one_smul x := zero_add x
  mul_smul g h x := add_assoc g.height h.height x

theorem allowed (x : ℤ) (g : W) (e : g • x = x) : g.height = 0 := by
  change g.height + x = x at e
  omega

theorem size : (desc 0 0 1).card = 3 := by rw [desc_card,dim]; decide

/-- A positive edit, a negative edit and a spare unit give three
different tickets at the same site. -/
theorem concentrated {X : Type} [MulAction W X] (x : X)
    (fix : ∀ g : W, g.height = 0 → g • x = x) :
    supp (desc 0 0 1) x = {x} ∧
      tickets 3 (desc 0 0 1) x = ({x} : Finset X) ×ˢ univ := by
  have e (j) (hj : j ∈ desc 0 0 1) : land x j = x := by
    have hz : j.1 = 0 := by
      have u := (mem_desc.mp hj).1
      omega
    apply fix
    simp [Routes.act,edits,T,hz]
  have hs : supp (desc 0 0 1) x = {x} := by
    obtain ⟨u,hu⟩ := card_pos.mp (size.symm ▸ (show 0 < 3 by decide))
    ext y
    rw [supp,mem_image,mem_singleton]
    constructor
    · rintro ⟨j,h,rfl⟩
      exact e j h
    rintro rfl
    exact ⟨_,hu,e _ hu⟩
  have h : weight (desc 0 0 1) x x = 3 := by
    rw [weight,filter_true_of_mem,size]
    exact e
  refine ⟨hs,?_⟩
  ext ⟨y,i⟩
  rw [mem_product,mem_singleton]
  constructor
  · intro hi
    refine ⟨?_,mem_univ _⟩
    have t := support_ticket x _ hi
    rwa [hs,mem_singleton] at t
  rintro ⟨rfl,_⟩
  rw [mem_tickets]
  dsimp only
  rw [h]
  exact i.isLt

theorem collapsed (x : ℤ) :
    supp (desc 0 0 1) x = {x} ∧
      tickets 3 (desc 0 0 1) x = ({x} : Finset ℤ) ×ˢ univ := by
  apply concentrated
  intro g h
  change g.height + x = x
  rw [h,zero_add]

/-- Equality in the threshold is allowed. A tie at the minimum in both
copies would fail. -/
theorem boundary (x : ℤ) :
    let U := tickets 3 (desc 0 0 1) x
    ¬ Prio.bad (M := 2) (Q := 3) (1/2) U U
      (fun _ i k => if i = 0 then k else 0) ∧
    Prio.bad (M := 2) (Q := 3) (1/2) U U (fun _ _ _ => 0) := by
  intro U
  have h : U = ({x} : Finset ℤ) ×ˢ (univ : Finset (Fin 3)) := (collapsed x).2
  have sorted : Prio.Good U U (fun _ k => k) := by
    refine ⟨(x,0),by simp [h],?_⟩
    rintro ⟨y,i⟩ hi ne
    simp only [h,mem_product,mem_singleton] at hi
    exact Fin.pos_iff_ne_zero.mpr (fun e => ne (Prod.ext hi.1 e))
  have tied : ¬ Prio.Good (Q := 3) U U (fun _ _ => 0) := by
    rintro ⟨a,_,win⟩
    have k (i : Fin 3) : (x,i) = a := by
      by_contra ne
      exact (lt_irrefl (0 : Fin 3)) (win (x,i) (by simp [h]) ne)
    have e : (0 : Fin 3) = 1 := congrArg Prod.snd ((k 0).trans (k 1).symm)
    contradiction
  norm_num [Prio.bad,Finset.univ_fin2,filter_insert,sorted,tied]
  exact (card_filter_le _ _).trans_eq (card_singleton _)

private theorem atMostOne {X : Type} (d : DecidableEq (Finset X)) (A : Finset X)
    (f : X → Finset X) (h : A.card = 1) : (@image X (Finset X) d f A).card ≤ 1 := by
  let := d
  exact card_image_le.trans_eq h

/-- The entire assignment theorem applies on this action even with
the smallest priority count passing the bound 4H² ≤ εQ. -/
theorem assignment :
    ∃ f : ℤ → Prio (Copies.copies (3*3) 1 (1/2)) 3 72, Measurable f ∧
      ∀ x, ¬Prio.bad (1/2) (tickets 3 (desc 0 0 1) x) (tickets 3 (desc 0 0 1) x) f := by
  let B (x : ℤ) := ({x} : Finset ℤ)
  have hB : Local.Listed B :=
    ⟨fun _ => id,fun _ => measurable_id,fun _ => measurable_of_countable _,
      fun _ _ h => ⟨0,(mem_singleton.mp h).symm⟩⟩
  let : MeasurableConstSMul W ℤ := ⟨fun _ => measurable_of_countable _⟩
  apply pick_list hB (fun _ => mem_singleton_self _)
    (fun _ _ h => congrArg B (mem_singleton.mp h)) _ (by decide : 0 < 1)
    (fun _ => Subset.rfl) size.le size (by decide) (by norm_num) le_rfl
    (by rw [size]; norm_num) (by norm_num) rfl
  intro x
  refine atMostOne _ _ _ ?_
  rw [(collapsed x).1,card_singleton]

#print axioms assignment
#print axioms collapsed
#print axioms boundary
end LampDimension.TicketAudit
