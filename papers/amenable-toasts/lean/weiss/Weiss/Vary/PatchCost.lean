/- Changed on 1 January 2027 for Lean 4.37.1 and Mathlib v4.37.1. The README of this folder lists the changes. -/
import Weiss.Vary.Cost
import FOne.PatchCost

/-! # Interior and exterior costs on the graph of each name -/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset Real
open FOne (SymmMoves Vec rate hood)

namespace Weiss.Vary
open FOne (FinObs border)
open FOne.Patch (obs_pi obs_map obs_pair obs_bin obs_app obs_pre obs_const obs_ite obs_prop
  obs_choose obs_hood_sum measurable_border mem_hood adj_rev cut_of_adj interior)

section Exterior
variable {G X : Type*} [Group G] [MulAction G X] {S : Finset G} {z : X → X} {m L : ℕ}

/-- The exterior data exclude the factor involving `R x`, which can vary
during a cell update even at a boundary point. -/
def exterior (S : Finset G) (z : X → X) (P : ℝ) (A : X → Chart m L) (U : X → Vec L) (a : X → X → Vec L)
    (x : X) (i : Fin L) : ℝ :=
  ∑ y ∈ thin (hood S) A i x with z x ≠ z y, Real.exp (rate P * ((U x i - U y i)^2 + a x y i))

theorem obs_exterior [MeasurableSpace X] [StandardBorelSpace X]
    (hm : ∀ g : G, Measurable (fun x : X => g • x)) (hz : Measurable z) (P : ℝ)
    {A : X → Chart m L} (hA : FinObs A)
    {U R : X → Vec L} {a : X → X → Vec L} (hfield : FOne.Field S U R a) :
    FinObs (exterior S z P A U a) := by
  apply obs_pi
  intro i
  simp only [exterior, thin, sum_filter]
  -- The observation argument only uses the live set as a function of the chart.
  generalize @Chart.live m L = live
  apply obs_hood_sum hm (S := S) (fun x y =>
    if i ∈ live (A x) ↔ i ∈ live (A y) then
      if z x ≠ z y then Real.exp (rate P * ((U x i - U y i)^2 + a x y i)) else 0 else 0)
  intro g hg
  have hu := obs_pair (obs_pair hfield.mu (obs_pre hfield.mu (hm g))) (hfield.ma g hg)
  have hb := obs_ite (p := fun x => z x ≠ z (g • x))
    (measurableSet_eq_fun hz (hz.comp (hm g))).compl
    (obs_map (fun t => Real.exp (rate P * ((t.1.1 i - t.1.2 i)^2 + t.2 i))) hu)
    (obs_const 0)
  exact obs_bin (fun p : Chart m L × Chart m L => fun v : ℝ =>
      if i ∈ live p.1 ↔ i ∈ live p.2 then v else 0)
    (obs_pair hA (obs_pre hA (hm g))) hb

theorem exterior_nonneg (S : Finset G) (z : X → X) (P : ℝ) (A : X → Chart m L)
    (U : X → Vec L) (a : X → X → Vec L) (x : X) (i : Fin L) :
    0 ≤ exterior S z P A U a x i :=
  sum_nonneg fun _ _ => (Real.exp_pos _).le

theorem exterior_inside (P : ℝ) (A : X → Chart m L) (U : X → Vec L) (a : X → X → Vec L)
    {x : X} (hx : ¬ border S z x) (i : Fin L) : exterior S z P A U a x i = 0 := by
  apply sum_eq_zero
  intro y hy
  obtain ⟨h, hne⟩ := mem_filter.mp hy
  exact (hx ⟨y, mem_hood.mp (mem_filter.mp h).1, hne⟩).elim

/-- Both endpoints of an exterior edge are boundary points, so neither
angle changes and all exterior data are valid for the new field as well. -/
theorem exterior_eq (hs : SymmMoves S) (P : ℝ) (A : X → Chart m L)
    {U U' : X → Vec L} {a a' : X → X → Vec L}
    (hu : ∀ x, border S z x → U' x = U x)
    (ha : ∀ x y, z x ≠ z y → a' x y = a x y) :
    exterior S z P A U' a' = exterior S z P A U a := by
  funext x i
  apply sum_congr rfl
  intro y hy
  obtain ⟨h, hne⟩ := mem_filter.mp hy
  have hed := mem_hood.mp (mem_filter.mp h).1
  rw [hu x ⟨y, hed, hne⟩, hu y ⟨x, adj_rev hs hed, Ne.symm hne⟩, ha x y hne]

theorem bill_split (P : ℝ) (S : Finset G) (z : X → X) (A : X → Chart m L)
    (U R : X → Vec L) (a : X → X → Vec L) (x : X) (i : Fin L) :
    bill P (hood S) (fun _ _ => 0) A U R a x i =
      bill P (interior S z) (exterior S z P A U a) A U R a x i := by
  let f (y : X) := Real.exp (rate P * ((U x i - U y i)^2 + a x y i - R x i))
  have he : exterior S z P A U a x i * Real.exp (-(rate P * R x i)) =
      ∑ y ∈ thin (hood S) A i x with z x ≠ z y, f y := by
    rw [exterior, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    unfold f
    rw [← Real.exp_add, mul_sub, sub_eq_add_neg (rate P * _) (rate P * R x i)]
  have hs := sum_filter_add_sum_filter_not (thin (hood S) A i x) (fun y => z x = z y) f
  have hthin : thin (interior S z) A i x =
      (thin (hood S) A i x).filter (fun y => z x = z y) := by
    ext y
    simp only [thin, FOne.Patch.interior, mem_filter, and_assoc, and_comm]
  by_cases hi : i ∈ (A x).live
  case neg => simp [bill, hi]
  simp only [bill, if_pos hi, FOne.bill, hthin]
  rw [zero_mul, zero_add, he]
  rw [add_comm (∑ y ∈ thin (hood S) A i x with z x ≠ z y, f y)]
  exact congrArg (fun t => R x i + t / rate P) hs.symm

theorem total_split (n : ℕ) (P : ℝ) (S : Finset G) (z : X → X) (A : X → Chart m L)
    (U R : X → Vec L) (a : X → X → Vec L) (x : X) :
    total n P S A U R a x =
      cost n P (interior S z) (exterior S z P A U a) A U R a x := by
  unfold total cost
  rw [show (∑ i, bill P (hood S) (fun _ _ => 0) A U R a x i) =
      ∑ i, bill P (interior S z) (exterior S z P A U a) A U R a x i from
    sum_congr rfl (fun i _ => bill_split P S z A U R a x i)]

end Exterior

section Transfer
variable {I X : Type*} {m L : ℕ}

/-- Relabel one neighborhood. Only the values at its vertices and the
coefficients on its incident edges enter the cost at the base point. -/
theorem cost_image (n : ℕ) (P : ℝ) (N : I → Finset I) (p : I → X)
    (E : X → Vec L) (A : X → Chart m L) (U R : X → Vec L) (a : X → X → Vec L)
    (u r : I → Vec L) (d : I → I → Vec L) (i : I)
    (hinj : Set.InjOn p ↑(N i)) (hu : u i = U (p i)) (hr : r i = R (p i))
    (hneigh : ∀ j ∈ N i, u j = U (p j)) (hedge : ∀ j ∈ N i, d i j = a (p i) (p j)) :
    cost n P N (fun j => E (p j)) (fun j => A (p j)) u r d i =
      cost n P (fun _ => (N i).image p) E A U R a (p i) := by
  have step (k : Fin L) : bill P N (fun j => E (p j)) (fun j => A (p j)) u r d i k =
      bill P (fun _ => (N i).image p) E A U R a (p i) k := by
    unfold bill
    by_cases hk : k ∈ (A (p i)).live
    case neg => rw [if_neg hk, if_neg hk]
    rw [if_pos hk, if_pos hk]
    have he : (∑ j ∈ thin N (fun j => A (p j)) k i,
          exp (rate P * ((U (p i) k - u j k)^2 + d i j k - R (p i) k))) =
        ∑ y ∈ thin (fun _ => (N i).image p) A k (p i),
          exp (rate P * ((U (p i) k - U y k)^2 + a (p i) y k - R (p i) k)) := by
      unfold thin
      rw [sum_filter, sum_filter, sum_image hinj]
      refine sum_congr rfl fun j hj => ?_
      rw [hneigh j hj, hedge j hj]
    unfold FOne.bill
    rw [hu, hr, he]
  unfold cost
  rw [hu, sum_congr rfl fun k _ => step k]

/-- Removing neighbors can only decrease cost. This also covers `P = 0`. -/
theorem cost_mono (n : ℕ) (P : ℝ) {N M : X → Finset X}
    (E : X → Vec L) (A : X → Chart m L) (U R : X → Vec L) (a : X → X → Vec L)
    (x : X) (h : N x ⊆ M x) :
    cost n P N E A U R a x ≤ cost n P M E A U R a x := by
  have hrate : 0 ≤ rate P := (show Even (8 : ℕ) from ⟨4, rfl⟩).pow_nonneg P
  apply add_le_add_right
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ (A x).live
  case neg => simp [bill, hi]
  simp only [bill, if_pos hi, FOne.bill]
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ hrate
  apply add_le_add_right
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ h) (fun _ _ _ => (Real.exp_pos _).le)

/-- Equality of the neighborhood at one point suffices for equality there. -/
theorem cost_congr (n : ℕ) (P : ℝ) {N M : X → Finset X}
    (E : X → Vec L) (A : X → Chart m L) (U R : X → Vec L) (a : X → X → Vec L)
    (x : X) (h : N x = M x) :
    cost n P N E A U R a x = cost n P M E A U R a x := by
  simp only [cost, bill, FOne.bill, thin, h]

end Transfer

end Weiss.Vary
