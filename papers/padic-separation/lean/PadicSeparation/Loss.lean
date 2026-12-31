import PadicSeparation.DiscBound
import PadicSeparation.Linear

/-! §3.2. Lemma 3 in logarithms and squared norms. -/
open Polynomial
namespace PadicSeparation
variable {p : ℕ} [hp : Fact p.Prime]

theorem half_discr {F : ℤ[X]} (irr : Irreducible F) (d : 1 ≤ F.natDegree) :
    ((↑F.discr : ℤ_[p]).valuation : ℝ) / 2 ≤
      (F.natDegree:ℝ) / 2 * Real.logb p F.natDegree +
      ((F.natDegree:ℝ)-1)*Real.logb p (M F) := by
  have pp : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have ne := discr_ne irr d
  have abs : 0 < |(↑F.discr : ℝ)| := by positivity
  have h := Real.logb_le_logb_of_le pp abs (discr_abs d)
  have v := constant_valuation (p := p) F.discr ne
  rw [M,Polynomial.map_C,mahlerMeasure_eq_leadingCoeff_mul_prod_roots,roots_C,leadingCoeff_C] at v
  simp only [Multiset.map_zero,Multiset.prod_zero,mul_one,Int.coe_castRingHom,Complex.norm_intCast] at v
  have n : 0 < (F.natDegree:ℝ) := by exact_mod_cast (show 0 < F.natDegree from d)
  have m := zero_lt_one.trans_le (M_ge irr.ne_zero)
  rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow,Real.logb_pow,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub d,Nat.cast_one] at h
  linarith

theorem lemma3 {F : ℤ[X]} (irr : Irreducible F) (d : 1 ≤ F.natDegree) :
    F.discr ≠ 0 ∧ ((↑F.discr : ℤ_[p]).valuation : ℝ) / 2 ≤
      (F.natDegree:ℝ) / 2 * Real.logb p F.natDegree +
      ((F.natDegree:ℝ)-1)*Real.logb p (M F) ∧
    ∀ x : ℤ_[p], ‖F.aeval x‖ < ‖(F.discr:ℤ_[p])‖ →
      ∃ z : ℤ_[p], F.aeval z = 0 ∧ ‖x-z‖^2 * ‖(F.discr:ℤ_[p])‖ ≤ ‖F.aeval x‖^2 := by
  refine ⟨discr_ne irr d,half_discr irr d,?_⟩
  intro x small
  obtain ⟨t,h⟩ := integral_congruence irr d x
  exact lemma3_of_congruence F x _ t h small

end PadicSeparation
