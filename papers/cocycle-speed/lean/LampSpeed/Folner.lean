import LampSpeed.FolnerAdd
import InvariantSampling.ChoicesFinite

/-! The right Følner criterion for the Laurent semidirect product.
Select heights first. They determine the finite set of lamp translations
required in the second application of the additive box argument. -/

open Finset LaurentPolynomial LampSpeed.Strip InvariantSampling.Choices
open scoped Classical
noncomputable section
namespace LampSpeed
namespace Folner

private theorem product_bound {m a b h k : ℕ}
    (ha : (6*m+1)*b ≤ (6*m+1+1)*a)
    (hh : (6*m+1)*k ≤ (6*m+1+1)*h) :
    2*m*(b*k) ≤ (2*m+1)*(a*h) := by
  have hb : (6*m+1)^2 * (b*k) ≤ (6*m+1+1)^2 * (a*h) := by
    rw [sq, sq, mul_mul_mul_comm, mul_mul_mul_comm (6*m+1+1) (6*m+1+1)]
    exact Nat.mul_le_mul ha hh
  have hc : 2*m * (6*m+1+1)^2 ≤ (2*m+1) * (6*m+1)^2 := by
    nlinarith
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (6*m+1)^2 by positivity)
  calc
    _ = 2*m*((6*m+1)^2 * (b*k)) := by ac_rfl
    _ ≤ 2*m*((6*m+1+1)^2 * (a*h)) := Nat.mul_le_mul_left _ hb
    _ = (2*m*(6*m+1+1)^2) * (a*h) := by ac_rfl
    _ ≤ ((2*m+1)*(6*m+1)^2) * (a*h) := Nat.mul_le_mul_right _ hc
    _ = _ := by ac_rfl

private theorem boundary_bound {G : Type} [Group G] (Q V : Finset G) (t : G) (m : ℕ)
    (sub : Q ∪ shift Q t ⊆ V)
    (h : 2*m*V.card ≤ (2*m+1)*Q.card) : m * boundary Q t ≤ Q.card := by
  have hc : (shift Q t).card = Q.card :=
    card_image_of_injective Q (fun _ _ e => mul_right_cancel e)
  have hp := card_union_add_card_inter Q (shift Q t)
  have hb : boundary Q t + 2*Q.card ≤ 2*V.card := by
    unfold boundary
    rw [card_sdiff_of_subset (show Q ∩ shift Q t ⊆ Q ∪ shift Q t from
      fun _ hx => mem_union_left _ (mem_inter.mp hx).1)]
    have hs := card_le_card sub
    have hq : Q.card ≤ V.card := card_le_card (subset_union_left.trans sub)
    omega
  nlinarith [Nat.mul_le_mul_left m hb]

variable {M : Type}

private def rect (A : Finset M) (H : Finset ℤ) : Finset (Wreath M) :=
  (A ×ˢ H).image (fun x => Wreath.mk x.1 x.2)

private theorem rect_card (A : Finset M) (H : Finset ℤ) :
    (rect A H).card = A.card * H.card := by
  unfold rect
  rw [card_image_of_injective, card_product]
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  exact Prod.ext (congrArg Wreath.lamp h) (congrArg Wreath.ht h)

private theorem rect_mem (A : Finset M) (H : Finset ℤ) (x : Wreath M) :
    x ∈ rect A H ↔ x.lamp ∈ A ∧ x.ht ∈ H := by
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := mem_image.mp h
    exact mem_product.mp hp
  · intro h
    exact mem_image.mpr ⟨(x.lamp,x.ht),mem_product.mpr h,rfl⟩

end Folner
open Folner

/-- A direct proof for arbitrary Laurent modules, including torsion
and modules of unbounded rank. -/
theorem rightFolner (M : Type) [AddCommGroup M] [Module R M] :
    RightFolner (Wreath M) := by
  intro S m
  obtain ⟨H,K,hH,hHK,hheight,hk⟩ := additive (S.image Wreath.ht) (6*m+1)
  let f (p : ℤ × Wreath M) := (T p.1 : R) • p.2.lamp
  obtain ⟨A,B,hA,hAB,hlamp,hb⟩ := additive ((H ×ˢ S).image f) (6*m+1)
  refine ⟨rect A H, (hA.product hH).image _, ?_⟩
  intro t ht
  refine boundary_bound _ (rect B K) _ _ (union_subset ?_ ?_) ?_
  · intro x hx
    obtain ⟨ha,hh⟩ := (rect_mem _ _ _).mp hx
    exact (rect_mem _ _ _).mpr ⟨hAB ha, hHK hh⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨ha,hh⟩ := (rect_mem _ _ _).mp hx
    exact (rect_mem _ _ _).mpr
      ⟨hlamp _ ha _ (mem_image.mpr ⟨(x.ht,t),mem_product.mpr ⟨hh,ht⟩,rfl⟩),
        hheight _ hh _ (mem_image_of_mem Wreath.ht ht)⟩
  · rw [rect_card, rect_card]
    exact product_bound hb hk

end LampSpeed
