/- Changed on 1 January 2027 for Lean 4.37.1 and Mathlib v4.37.1. The README of this folder lists the changes. -/
import FOne.PatchObs

/-! # Splitting the cost into interior and exterior sums -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset

namespace FOne.Patch

section Exterior
variable {G X : Type*} [Group G] [MulAction G X] {S : Finset G} {z : X → X} {m : ℕ}

def interior (S : Finset G) (z : X → X) (x : X) : Finset X :=
  (hood S x).filter fun y => z x = z y

theorem mem_interior {x y : X} :
    y ∈ interior S z x ↔ Adj S x y ∧ z x = z y := by
  rw [interior, mem_filter, mem_hood]

/-- The exterior data exclude the factor involving `R x`, which can vary
during a cell update even at a boundary point. -/
def exterior (S : Finset G) (z : X → X) (P : ℝ) (U : X → Vec m) (a : X → X → Vec m)
    (x : X) (i : Fin m) : ℝ :=
  ∑ y ∈ hood S x with z x ≠ z y, Real.exp (rate P * ((U x i - U y i)^2 + a x y i))

theorem obs_exterior [MeasurableSpace X] [StandardBorelSpace X]
    (hm : ∀ g : G, Measurable (fun x : X => g • x)) (hz : Measurable z) (P : ℝ)
    {U R : X → Vec m} {a : X → X → Vec m} (hfield : Field S U R a) :
    FinObs (exterior S z P U a) := by
  apply obs_pi
  intro i
  simp only [exterior, sum_filter]
  apply obs_hood_sum hm (S := S) (fun x y =>
    if z x ≠ z y then Real.exp (rate P * ((U x i - U y i)^2 + a x y i)) else 0)
  intro g hg
  have hu := obs_pair (obs_pair hfield.mu (obs_pre hfield.mu (hm g))) (hfield.ma g hg)
  have hb : MeasurableSet {x | z x ≠ z (g • x)} := by
    have e : {x | z x ≠ z (g • x)} = {x | z x = (z ∘ fun y => g • y) x}ᶜ :=
      Set.ext fun _ => Iff.rfl
    rw [e]
    exact (measurableSet_eq_fun hz (hz.comp (hm g))).compl
  have h1 := obs_map (fun t => Real.exp (rate P * ((t.1.1 i - t.1.2 i)^2 + t.2 i))) hu
  have h2 := obs_ite (p := fun x => z x ≠ z (g • x)) hb h1 (obs_const 0)
  exact h2

theorem exterior_nonneg (S : Finset G) (z : X → X) (P : ℝ)
    (U : X → Vec m) (a : X → X → Vec m) (x : X) (i : Fin m) :
    0 ≤ exterior S z P U a x i :=
  sum_nonneg fun _ _ => (Real.exp_pos _).le

theorem exterior_inside (P : ℝ) (U : X → Vec m) (a : X → X → Vec m)
    {x : X} (hx : ¬ border S z x) (i : Fin m) : exterior S z P U a x i = 0 := by
  apply sum_eq_zero
  intro y hy
  obtain ⟨h, hne⟩ := mem_filter.mp hy
  exact (hx ⟨y, mem_hood.mp h, hne⟩).elim

/-- Both endpoints of an exterior edge are boundary points, so neither
angle changes and all exterior data are valid for the new field as well. -/
theorem exterior_eq (hs : SymmMoves S) (P : ℝ)
    {U U' : X → Vec m} {a a' : X → X → Vec m}
    (hu : ∀ x, border S z x → U' x = U x)
    (ha : ∀ x y, z x ≠ z y → a' x y = a x y) :
    exterior S z P U' a' = exterior S z P U a := by
  funext x i
  apply sum_congr rfl
  intro y hy
  obtain ⟨h, hne⟩ := mem_filter.mp hy
  have hed := mem_hood.mp h
  rw [hu x ⟨y, hed, hne⟩, hu y ⟨x, adj_rev hs hed, Ne.symm hne⟩, ha x y hne]

theorem bill_split (P : ℝ) (S : Finset G) (z : X → X)
    (U R : X → Vec m) (a : X → X → Vec m) (x : X) (i : Fin m) :
    bill P (hood S) (fun _ _ => 0) U R a x i =
      bill P (interior S z) (exterior S z P U a) U R a x i := by
  let f (y : X) := Real.exp (rate P * ((U x i - U y i)^2 + a x y i - R x i))
  have he : exterior S z P U a x i * Real.exp (-(rate P * R x i)) =
      ∑ y ∈ hood S x with z x ≠ z y, f y := by
    rw [exterior, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    unfold f
    rw [← Real.exp_add, mul_sub, sub_eq_add_neg (rate P * _) (rate P * R x i)]
  have hs := sum_filter_add_sum_filter_not (hood S x) (fun y => z x = z y) f
  unfold bill
  rw [zero_mul, zero_add, he]
  rw [add_comm (∑ y ∈ hood S x with z x ≠ z y, f y)]
  exact congrArg (fun t => R x i + t / rate P) hs.symm

theorem total_split (n : ℕ) (P : ℝ) (S : Finset G) (z : X → X) (A : X → Tests m)
    (U R : X → Vec m) (a : X → X → Vec m) (x : X) :
    total n P S A U R a x =
      cost n P (interior S z) (exterior S z P U a) A U R a x := by
  unfold total cost
  rw [show (∑ i, bill P (hood S) (fun _ _ => 0) U R a x i) =
      ∑ i, bill P (interior S z) (exterior S z P U a) U R a x i from
    sum_congr rfl (fun i _ => bill_split P S z U R a x i)]

end Exterior

section Transfer
variable {I X : Type*} {m : ℕ}

/-- Relabel one neighborhood. Only the values at its vertices and the
coefficients on its incident edges enter the cost at the base point. -/
theorem cost_image (n : ℕ) (P : ℝ) (N : I → Finset I) (p : I → X)
    (E : X → Vec m) (A : X → Tests m) (U R : X → Vec m) (a : X → X → Vec m)
    (u r : I → Vec m) (d : I → I → Vec m) (i : I)
    (hinj : Set.InjOn p ↑(N i)) (hu : u i = U (p i)) (hr : r i = R (p i))
    (hneigh : ∀ j ∈ N i, u j = U (p j)) (hedge : ∀ j ∈ N i, d i j = a (p i) (p j)) :
    cost n P N (fun j => E (p j)) (fun j => A (p j)) u r d i =
      cost n P (fun _ => (N i).image p) E A U R a (p i) := by
  unfold cost
  rw [hu]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  unfold bill
  rw [hu, hr, sum_image hinj]
  have he : (∑ j ∈ N i, Real.exp (rate P * ((U (p i) k - u j k)^2 + d i j k - R (p i) k))) =
      ∑ j ∈ N i, Real.exp (rate P *
        ((U (p i) k - U (p j) k)^2 + a (p i) (p j) k - R (p i) k)) := by
    refine sum_congr rfl fun j hj => ?_
    rw [hneigh j hj, hedge j hj]
  rw [he]

/-- Removing neighbors can only decrease cost. This also covers `P = 0`. -/
theorem cost_mono (n : ℕ) (P : ℝ) {N M : X → Finset X}
    (E : X → Vec m) (A : X → Tests m) (U R : X → Vec m) (a : X → X → Vec m)
    (x : X) (h : N x ⊆ M x) :
    cost n P N E A U R a x ≤ cost n P M E A U R a x := by
  have hrate : 0 ≤ rate P := (show Even (8 : ℕ) from ⟨4, rfl⟩).pow_nonneg P
  apply add_le_add_right
  apply sum_le_sum
  intro i _
  unfold bill
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ hrate
  apply add_le_add_right
  exact sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => (Real.exp_pos _).le)

/-- Equality of the neighborhood at one point suffices for equality there. -/
theorem cost_congr (n : ℕ) (P : ℝ) {N M : X → Finset X}
    (E : X → Vec m) (A : X → Tests m) (U R : X → Vec m) (a : X → X → Vec m)
    (x : X) (h : N x = M x) :
    cost n P N E A U R a x = cost n P M E A U R a x := by
  simp only [cost, bill, h]

end Transfer
end FOne.Patch
