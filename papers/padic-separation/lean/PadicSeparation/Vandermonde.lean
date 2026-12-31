import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Vandermonde

/-! # §3.1. Hadamard's inequality for complex Vandermonde matrices -/

noncomputable section
open Matrix Finset
open scoped ComplexOrder Matrix
namespace PadicSeparation

variable {n : ℕ}

namespace Hadamard

/-- A unit upper bound on the arithmetic mean gives the same bound
on the product by multiplying the inequalities u ≤ exp (u - 1). -/
theorem product (v : Fin n → ℝ) (nonneg : ∀ i, 0 ≤ v i)
    (sum : ∑ i, v i ≤ n) : ∏ i, v i ≤ 1 := by
  calc
    _ ≤ ∏ i, Real.exp (v i - 1) := by
      apply prod_le_prod₀ (fun i _ => nonneg i)
      intro i _
      simpa using Real.add_one_le_exp (v i - 1)
    _ ≤ 1 := by
      rw [← Real.exp_sum,Real.exp_le_one_iff,sum_sub_distrib,sub_nonpos]
      simpa using sum

/-- If every row has norm at most one, the Gram matrix has trace at
most n. Its determinant is the squared norm of the determinant. -/
theorem normalized (A : Matrix (Fin n) (Fin n) ℂ) (rows : ∀ i, ∑ j, ‖A i j‖^2 ≤ 1) :
    ‖A.det‖^2 ≤ 1 := by
  let h := isHermitian_mul_conjTranspose_self A
  let v := h.eigenvalues
  have d : ‖A.det‖^2 = ∏ i, v i := by
    apply Complex.ofReal_injective
    rw [Complex.sq_norm,← Complex.mul_conj,← Complex.star_def,← det_conjTranspose,
      ← det_mul,h.det_eq_prod_eigenvalues,Complex.ofReal_prod]
    rfl
  have t : ∑ i, v i = ∑ i, ∑ j, ‖A i j‖^2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_sum]
    change (∑ i, (h.eigenvalues i : ℂ)) = _
    refine h.trace_eq_sum_eigenvalues.symm.trans ?_
    simp only [trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,
      Complex.star_def,Complex.mul_conj,Complex.sq_norm,Complex.ofReal_sum]
  rw [d]
  refine product v (eigenvalues_self_mul_conjTranspose_nonneg A) ?_
  rw [t]
  simpa using (sum_le_sum (s := univ) (fun i _ => rows i))

/-- Hadamard with an arbitrary positive upper bound on the norm of each row. -/
theorem rows (A : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℝ)
    (pos : ∀ i, 0 < b i) (bound : ∀ i, ∑ j, ‖A i j‖^2 ≤ b i ^ 2) :
    ‖A.det‖^2 ≤ ∏ i, (b i)^2 := by
  let c (i) := (b i : ℂ)⁻¹
  have norm (i) : ‖c i‖ = (b i)⁻¹ := by
    rw [show c i = (b i : ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (pos i)]
  have unit (i) : ∑ j, ‖(diagonal c * A) i j‖^2 ≤ 1 := by
    simp only [diagonal_mul,norm_mul,norm,mul_pow,inv_pow,← Finset.mul_sum]
    exact (inv_mul_le_iff₀ (pow_pos (pos i) 2)).mpr (by simpa using bound i)
  have h := normalized _ unit
  rw [det_mul,det_diagonal,norm_mul,mul_pow,norm_prod,← Finset.prod_pow] at h
  simp only [norm,inv_pow,prod_inv_distrib] at h
  exact (inv_mul_le_iff₀ (prod_pos fun i _ => pow_pos (pos i) 2)).mp h |>.trans_eq (mul_one _)

end Hadamard

/-- The i-th row (1, xᵢ, ..., xᵢ^(n-1)) has Euclidean norm at most
√n times max(1, ‖xᵢ‖)^(n-1). -/
theorem vandermonde_row (x : Fin n → ℂ) (i : Fin n) :
    ∑ j, ‖vandermonde x i j‖^2 ≤ (Real.sqrt n * (max 1 ‖x i‖)^(n-1))^2 := by
  let b := max 1 ‖x i‖
  have base : 1 ≤ b := le_max_left _ _
  have row (j : Fin n) : ‖vandermonde x i j‖^2 ≤ (b^(n-1))^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [vandermonde_apply,norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ base (by omega))
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    using sum_le_sum (s := univ) (fun j _ => row j)

/-- Squared Vandermonde estimate in §3.1. No distinctness hypothesis on x. -/
theorem vandermonde_bound (hn : 1 ≤ n) (x : Fin n → ℂ) :
    ‖(vandermonde x).det‖^2 ≤ (n:ℝ)^n * (∏ i, max 1 ‖x i‖)^(2*(n-1)) := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  let b (i : Fin n) := Real.sqrt n * (max 1 ‖x i‖)^(n-1)
  have p (i : Fin n) : 0 < b i := by unfold b; positivity
  refine (Hadamard.rows _ b p (vandermonde_row x)).trans_eq ?_
  simp only [b,mul_pow,Real.sq_sqrt h.le,prod_mul_distrib,prod_const,
    card_univ,Fintype.card_fin,Finset.prod_pow]
  rw [← pow_mul,Nat.mul_comm (n-1)]

end PadicSeparation
