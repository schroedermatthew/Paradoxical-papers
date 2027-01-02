import FOne.Critical

/-! # Elementary bounds and the exponential row inequality -/
set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Real

namespace FOne

variable {V : Type*} {n m : ℕ} {P : ℝ} {N : V → Finset V} {ext : V → Vec m}
  {bd : V → Prop} {A : V → Tests m} {u r : V → Vec m} {a : V → V → Vec m}

theorem rate_pos (h : 0 < P) : 0 < rate P := pow_pos h _
theorem Scale.rate_pos (h : Scale n m P) : 0 < rate P := FOne.rate_pos h.pos

theorem heat_nonneg (n : ℕ) (A : Tests m) (u : Vec m) : 0 ≤ heat n A u :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

theorem Skew.diag (ha : Skew a) (x : V) (i : Fin m) : a x x i = 0 := by
  linarith [ha x x i]

theorem kernel_sum [Fintype V] (P : ℝ) (N : V → Finset V)
    (u r : V → Vec m) (a : V → V → Vec m) (x : V) (i : Fin m) :
    (∑ y, kernel P N u r a x y i) =
    ∑ y ∈ N x, exp (rate P * ((u x i - u y i)^2 + a x y i - r x i)) := by
  simp only [kernel, ← sum_filter]
  congr 1
  ext y
  simp

theorem kernel_nonneg (P : ℝ) (N : V → Finset V) (u r : V → Vec m) (a : V → V → Vec m)
    (x y : V) (i : Fin m) : 0 ≤ kernel P N u r a x y i := by
  unfold kernel
  split
  · exact (exp_pos _).le
  · exact le_rfl

theorem Cell.term_le (h : Cell P N ext bd) (u r : V → Vec m) (a : V → V → Vec m)
    {x y : V} (hy : y ∈ N x) (i : Fin m) :
    exp (rate P * ((u x i - u y i)^2 + a x y i - r x i)) ≤
      ext x i * exp (-(rate P * r x i)) +
       ∑ z ∈ N x, exp (rate P * ((u x i - u z i)^2 + a x z i - r x i)) :=
  le_add_of_nonneg_of_le (mul_nonneg (h.nonneg x i) (exp_pos _).le)
    (single_le_sum (f := fun z => exp (rate P * ((u x i - u z i)^2 + a x z i - r x i)))
      (fun _ _ => (exp_pos _).le) hy)

theorem Cell.bill_ge (h : Cell P N ext bd) (hp : 0 < P) (u r : V → Vec m)
    (a : V → V → Vec m) {x y : V} (hy : y ∈ N x) (i : Fin m) :
    (u x i - u y i)^2 + a x y i ≤ bill P N ext u r a x i := by
  unfold bill
  rw [← sub_le_iff_le_add', le_div_iff₀ (rate_pos hp), mul_comm]
  exact le_trans (le_of_add_le_of_nonneg_left (Real.add_one_le_exp _) zero_le_one)
    (h.term_le u r a hy i)

theorem Cell.bill_nonneg (h : Cell P N ext bd) (hp : 0 < P) (ha : Skew a)
    (u r : V → Vec m) (x : V) (i : Fin m) : 0 ≤ bill P N ext u r a x i := by
  simpa only [sub_self, zero_pow (by decide : 2 ≠ 0), ha.diag, add_zero] using
    h.bill_ge hp u r a (h.refl x) i

theorem Cell.bill_le_cost (h : Cell P N ext bd) (hp : 0 < P) (ha : Skew a) (n : ℕ)
    (A : V → Tests m) (u r : V → Vec m) (x : V) (i : Fin m) :
    bill P N ext u r a x i ≤ cost n P N ext A u r a x :=
  le_add_of_nonneg_of_le (heat_nonneg ..)
    (single_le_sum (f := bill P N ext u r a x) (fun _ _ => h.bill_nonneg hp ha u r x _)
      (mem_univ _))

theorem Cell.r_le (h : Cell P N ext bd) (hp : 0 < P) (u r : V → Vec m)
    (a : V → V → Vec m) (x : V) (i : Fin m) : r x i ≤ bill P N ext u r a x i :=
  le_add_of_nonneg_right (div_nonneg
    (le_trans (exp_pos _).le (h.term_le u r a (h.refl x) i)) (rate_pos hp).le)

theorem twice_le_exp (z : ℝ) : 2 * z ≤ exp z := by
  rcases le_total z 0 with hz|hz
  · linarith [exp_pos z]
  have h1 : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  have h2 : z ≤ exp (z-1) := by linarith [add_one_le_exp (z-1)]
  simpa only [← exp_add, add_sub_cancel, add_sub_cancel_left, add_sub_cancel_right, add_sub_assoc]
    using (mul_le_mul h1 h2 hz (exp_pos 1).le)

theorem Cell.abs_r_le (h : Cell P N ext bd) (hp : 0 < P) (ha : Skew a)
    (u r : V → Vec m) (x : V) (i : Fin m) : |r x i| ≤ bill P N ext u r a x i := by
  refine abs_le'.mpr ⟨h.r_le hp u r a x i, ?_⟩
  unfold bill
  rw [← sub_le_iff_le_add', le_div_iff₀ (rate_pos hp)]
  refine le_trans ?_ ((twice_le_exp _).trans (h.term_le u r a (h.refl x) i))
  rw [ha.diag]
  exact le_of_eq (by ring)

theorem Cell.abs_skew_le (h : Cell P N ext bd) (hp : 0 < P) (ha : Skew a)
    (u r : V → Vec m) {x y : V} (hy : y ∈ N x) (i : Fin m) :
    |a x y i| ≤ max (bill P N ext u r a x i) (bill P N ext u r a y i) := by
  refine abs_le'.mpr ⟨le_max_of_le_left ?_, le_max_of_le_right ?_⟩
  · exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) (h.bill_ge hp u r a hy i)
  · rw [← ha y x i]
    exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) (h.bill_ge hp u r a (h.symm x y hy) i)

end FOne
