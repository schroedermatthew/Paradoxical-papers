import PadicSeparation.Polynomials
import Mathlib.NumberTheory.MahlerMeasure

/-! # §2. Mahler measure controls every factor, including repeated small factors -/

noncomputable section
open Polynomial
namespace PadicSeparation

def M (P : ℤ[X]) := (P.map (Int.castRingHom ℂ)).mahlerMeasure

theorem root_formula (P : ℤ[X]) :
    let Q := P.map (Int.castRingHom ℂ)
    M P = ‖Q.leadingCoeff‖ * (Q.roots.map (fun a => max 1 ‖a‖)).prod :=
  mahlerMeasure_eq_leadingCoeff_mul_prod_roots _

theorem M_mul (P Q : ℤ[X]) : M (P*Q) = M P * M Q :=
  mapMahlerMeasure_mul (Int.castRingHom ℂ) P Q

theorem M_ge {P : ℤ[X]} (h : P ≠ 0) : 1 ≤ M P := one_le_mahlerMeasure_of_ne_zero h

theorem M_factor {P F : ℤ[X]} (h : P ≠ 0) (dvd : F ∣ P) : M F ≤ M P := by
  obtain ⟨Q,rfl⟩ := dvd
  rw [M_mul]
  have ne := mul_ne_zero_iff.mp h
  exact le_mul_of_one_le_right (zero_le_one.trans (M_ge ne.1)) (M_ge ne.2)

/-- (4), using the squared coefficient estimate over the complex numbers. -/
theorem factor_bound {P F : ℤ[X]} {N : ℕ} {a : ℝ}
    (h : allowed N ⌊(N : ℝ)^a⌋₊ P) (dvd : F ∣ P) :
    M F ≤ M P ∧ M P ≤ Real.sqrt ((N : ℝ)+1) * (N : ℝ)^a := by
  refine ⟨M_factor h.1 dvd,?_⟩
  let Q := P.map (Int.castRingHom ℂ)
  have b : Q.supNorm ≤ (N : ℝ)^a := by
    obtain ⟨i,hi⟩ := Q.exists_eq_supNorm
    rw [hi,show Q.coeff i = ((P.coeff i : ℤ) : ℂ) by simp [Q],Complex.norm_intCast]
    apply le_trans _ (Nat.floor_le (show 0 ≤ (N : ℝ)^a by positivity))
    exact_mod_cast h.2.2 i
  have hd : Q.natDegree ≤ N := natDegree_map_le.trans h.2.1
  exact (mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm Q).trans
    (mul_le_mul (Real.sqrt_le_sqrt (add_le_add_left (Nat.cast_le.mpr hd) _)) b
      Q.supNorm_nonneg (Real.sqrt_nonneg _))

/-- Section 4.2, the first group of small-degree factors is finite. -/
theorem small_finite (R : ℕ) : {F : ℤ[X] | F.natDegree ≤ R ∧ M F ≤ 2}.Finite := by
  simpa only [NNReal.coe_ofNat,M] using finite_mahlerMeasure_le R 2

/-- Section 4.2, the count includes multiplicities. -/
theorem large_count {I : Type} [Fintype I] (F : I → ℤ[X]) (h : ∀ i, 2 < M (F i))
    {B : ℝ} (bound : (∏ i, M (F i)) ≤ B) :
    (Fintype.card I : ℝ) ≤ Real.logb 2 B := by
  have pow : (2 : ℝ)^(Fintype.card I) ≤ B := by
    simpa using (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : I => (2:ℝ))
      (fun _ _ => by norm_num) (fun i _ => (h i).le)).trans bound
  exact (Real.le_logb_iff_rpow_le (by norm_num) (lt_of_lt_of_le (by positivity) pow)).mpr
    (by simpa only [Real.rpow_natCast] using pow)

end PadicSeparation
