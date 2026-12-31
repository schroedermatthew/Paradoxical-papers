import PadicSeparation.TestRoots

/-! # §2. The two upper bounds for evaluations at the test roots -/
noncomputable section
open Polynomial Finset
namespace PadicSeparation.TestRoots

variable {m : ℕ}

/-- Multiply one bound for each complex root, with multiplicities. -/
theorem root_cost (S : Multiset ℂ) (v : ℂ → ℂ)
    (cost : ∀ z, ‖v z‖ ≤ 3*(max 1 ‖z‖)^m) :
    ‖(S.map v).prod‖ ≤ 3^S.card * ((S.map fun z => max 1 ‖z‖).prod)^m := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons z T ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,norm_mul,
      Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,pow_succ,mul_pow]
    refine (mul_le_mul (cost z) ih (norm_nonneg _) (by positivity)).trans_eq ?_
    ring

theorem weighted (F : ℤ[X]) (v : ℂ → ℂ) (cost : ∀ z, ‖v z‖ ≤ 3*(max 1 ‖z‖)^m) :
    let G := F.map (Int.castRingHom ℂ)
    ‖G.leadingCoeff^m * (G.roots.map v).prod‖ ≤ 3^F.natDegree * (M F)^m := by
  let G := F.map (Int.castRingHom ℂ)
  have d : G.roots.card = F.natDegree :=
    (IsAlgClosed.splits _).natDegree_eq_card_roots.symm.trans (degree F)
  have c := root_cost G.roots v cost
  rw [d] at c
  change ‖G.leadingCoeff^m * (G.roots.map v).prod‖ ≤ _
  rw [norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_left c (pow_nonneg (norm_nonneg _) m)).trans_eq ?_
  rw [root_formula]
  change _ = _ * (‖G.leadingCoeff‖ * (G.roots.map fun z => max 1 ‖z‖).prod)^m
  rw [mul_pow]
  ring

/-- The per-coordinate estimate used in recording the dyadic sizes. -/
theorem coordinate (F : ℤ[X]) {z : ℂ} (b : ‖z‖ ≤ 2) :
    ‖(F.map (Int.castRingHom ℂ)).eval z‖ ≤ 3^F.natDegree * M F := by
  have c (w : ℂ) : ‖z-w‖ ≤ 3 * (max 1 ‖w‖)^1 := by
    rw [pow_one]
    refine (norm_sub_le z w).trans ?_
    linarith [le_max_left (1:ℝ) ‖w‖,le_max_right (1:ℝ) ‖w‖]
  rw [(IsAlgClosed.splits _).eval_eq_prod_roots]
  simpa only [pow_one] using weighted F (fun w => z-w) c

theorem test_value (m : ℕ) (z : ℂ) : ‖(P m).eval z‖ ≤ 3*(max 1 ‖z‖)^m := by
  rw [eval_P]
  refine (norm_add_le _ _).trans ?_
  rw [norm_pow,Complex.norm_ofNat]
  have a := pow_le_pow_left₀ (norm_nonneg z) (le_max_right 1 ‖z‖) m
  have b := one_le_pow₀ (le_max_left 1 ‖z‖) (n := m)
  linarith

/-- Inequality (7). Exchange the two polynomials in the resultant.
The sign has norm one. -/
theorem upper_product (hm : 1 ≤ m) (F : ℤ[X]) :
    ‖((P m).roots.map (fun z => (F.map (Int.castRingHom ℂ)).eval z)).prod‖ ≤
      3^F.natDegree * (M F)^m := by
  let G := F.map (Int.castRingHom ℂ)
  have d : (P m).natDegree = m := natDegree_X_pow_sub_C _
  have e := resultant_eq_prod_eval G (P m) m d.le (IsAlgClosed.splits _)
  have dg : G.natDegree = F.natDegree := degree F
  rw [dg] at e
  rw [product hm F,← resultant_map_map,map_D,resultant_comm,norm_mul,norm_pow,
    norm_neg,norm_one,one_pow,one_mul,e]
  exact weighted F (fun w => (P m).eval w) (test_value m)

end PadicSeparation.TestRoots
