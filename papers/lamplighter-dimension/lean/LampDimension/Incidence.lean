import LampDimension.Lists
import LampDimension.Tickets
import Mathlib.MeasureTheory.Group.Arithmetic

/-! # §4. The list of sites in a window and the inverse incidence list -/

open LampSpeed.Phase Finset
open scoped Classical
noncomputable section
namespace LampDimension.Routes
open LampDimension.Bernoulli
variable {m H M K Q : ℕ} {X : Type} [MulAction W X]

def supp (A : Finset (Frame m)) (x : X) := A.image (land x)

def readers (A : Finset (Frame m)) (x : X) := A.image fun j => (act j)⁻¹ • x

theorem incidence (A : Finset (Frame m)) (x y : X) :
    y ∈ supp A x ↔ x ∈ readers A y := by
  simp only [supp,readers,land,mem_image,inv_smul_eq_iff]
  simp only [eq_comm]

theorem support_degree (A : Finset (Frame m)) (x : X) :
    ((supp A x).biUnion (readers A)).card ≤ A.card * A.card := by
  refine card_biUnion_le.trans ?_
  have h := sum_le_sum (s := supp A x) fun y _ =>
    (show (readers A y).card ≤ A.card from card_image_le)
  rw [sum_const,smul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ card_image_le)

theorem support_ticket {A : Finset (Frame m)} (x : X) :
    ∀ z ∈ tickets H A x, z.1 ∈ supp A x :=
  fun _ h => mem_image.mpr (has_land ((Nat.zero_le _).trans_lt (mem_tickets.mp h)))

variable [MeasurableSpace X]

omit [MulAction W X] in
theorem count_meas {ι : Type} (S : Finset ι) (P : ι → X → Prop)
    (test : ∀ i, Measurable (P i)) :
    Measurable fun x => (S.filter fun i => P i x).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have eq : (fun x => ((insert i S).filter fun j => P j x).card) =
        fun x => if P i x then (S.filter fun j => P j x).card + 1
          else (S.filter fun j => P j x).card := by
      funext x
      by_cases h : P i x <;> simp [filter_insert,h,hi]
    rw [eq]
    exact Measurable.ite (test i).setOf (ih.add measurable_const) ih

omit [MulAction W X] in
theorem listed_image {ι : Type} (A : Finset ι) (f : ι → X → X)
    (m : ∀ j, Measurable (f j)) : Local.Listed fun x => A.image fun j => f j x := by
  rcases A.eq_empty_or_nonempty with rfl | ne
  · refine ⟨fun _ => id,fun _ => measurable_id,?_,?_⟩
    · intro n
      simp
    simp
  let : Nonempty ↥A := ne.to_subtype
  obtain ⟨e,onto⟩ := exists_surjective_nat ↥A
  refine ⟨fun i => f (e i).val,fun _ => m _,?_,?_⟩
  · intro i
    have yes (x : X) : f (e i).val x ∈ A.image (fun j => f j x) :=
      mem_image_of_mem _ (e i).prop
    simp only [yes]
    exact measurable_const
  intro x y hy
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  obtain ⟨i,t⟩ := onto ⟨j,hj⟩
  exact ⟨i,by simp only [t]⟩

variable [MeasurableConstSMul W X]

theorem listed_supp (A : Finset (Frame m)) : Local.Listed (supp (X := X) A) :=
  listed_image A (fun j x => act j • x) (fun _ => measurable_const_smul _)

theorem listed_readers (A : Finset (Frame m)) : Local.Listed (readers (X := X) A) :=
  listed_image A (fun j x => (act j)⁻¹ • x) (fun _ => measurable_const_smul _)

theorem weight_meas [MeasurableEq X] (A : Finset (Frame m))
    (e : X → X) (he : Measurable e) : Measurable (fun x => weight A x (e x)) :=
  count_meas A (fun i x => land x i = e x) (fun i => (measurable_const_smul (act i)).eq he)

end LampDimension.Routes
