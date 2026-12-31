import PadicSeparation.Mahler
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! # §2. The integral determinant in (6) for a test polynomial of positive degree -/
noncomputable section
open Polynomial Finset
namespace PadicSeparation
namespace TestRoots

variable {m : ℕ}

def D (m : ℕ) : ℤ[X] := X^m - C (-2)
def P (m : ℕ) : ℂ[X] := X^m - C (-2)

theorem monic (hm : 1 ≤ m) : (D m).Monic := monic_X_pow_sub_C _ (by omega)

theorem map_D : (D m).map (Int.castRingHom ℂ) = P m := by
  simp only [D,P,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C]
  norm_num

theorem irreducible (hm : 1 ≤ m) : Irreducible (D m) := by
  have prime : (Ideal.span {(2:ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
  have z : m ≠ 0 := by omega
  refine irreducible_of_eisenstein_criterion prime ?_ ?_ ?_ ?_ (monic hm).isPrimitive
  · rw [(monic hm).leadingCoeff,Ideal.mem_span_singleton]
    norm_num
  · intro n hn
    have ne : n ≠ m := by
      have a : n < (D m).natDegree := coe_lt_degree.mp hn
      rw [D,natDegree_X_pow_sub_C] at a
      exact a.ne
    rw [D,coeff_sub,coeff_X_pow,ite_eq_right ne,coeff_C,Ideal.mem_span_singleton]
    split <;> norm_num
  · rw [← natDegree_pos_iff_degree_pos,D,natDegree_X_pow_sub_C]
    exact hm
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,D,coeff_sub,coeff_X_pow,
      ite_eq_right (Ne.symm z),coeff_C_zero]
    norm_num

theorem irreducible_rat (hm : 1 ≤ m) :
    Irreducible ((D m).map (algebraMap ℤ ℚ)) :=
  (monic hm).isPrimitive.irreducible_iff_irreducible_map_fraction_map.mp (irreducible hm)

/-- The integral resultant is nonzero since the rational test polynomial
is irreducible and has degree strictly greater than the degree of F. -/
theorem certificate (hm : 1 ≤ m) (F : ℤ[X]) (ne : F ≠ 0) (lt : F.natDegree < m) :
    (D m).resultant F m F.natDegree ≠ 0 := by
  let q := algebraMap ℤ ℚ
  have inj : Function.Injective q := by
    intro x y
    simp [q]
  have dg : ((D m).map q).natDegree = m := by
    rw [natDegree_map_eq_of_injective inj,D,natDegree_X_pow_sub_C]
  have df := natDegree_map_eq_of_injective inj F
  have n : F.map q ≠ 0 := (Polynomial.map_ne_zero_iff inj).mpr ne
  have cop : IsCoprime ((D m).map q) (F.map q) := by
    apply (irreducible_rat hm).coprime_iff_not_dvd.mpr
    intro dvd
    have h := natDegree_le_of_dvd dvd n
    rw [dg,df] at h
    exact lt.not_ge h
  intro e
  have eq := resultant_map_map (D m) F m F.natDegree q
  rw [e,map_zero] at eq
  exact (resultant_eq_zero_iff.mp (by rw [dg,df]; exact eq)).2 cop

theorem degree (F : ℤ[X]) : (F.map (Int.castRingHom ℂ)).natDegree = F.natDegree :=
  natDegree_map_eq_of_injective (by intro i j; simp) F

theorem eval_P (z : ℂ) : (P m).eval z = z^m + 2 := by simp [P]

/-- Change from the integral determinant to evaluation at all complex roots. -/
theorem product (hm : 1 ≤ m) (F : ℤ[X]) :
    ((P m).roots.map (fun z => (F.map (Int.castRingHom ℂ)).eval z)).prod =
      Int.castRingHom ℂ ((D m).resultant F m F.natDegree) := by
  rw [← resultant_map_map,map_D]
  have dg : (P m).natDegree = m := natDegree_X_pow_sub_C _
  have mon : (P m).Monic := monic_X_pow_sub_C _ (by omega)
  have e := resultant_eq_prod_eval (P m) _ _ (degree F).le (IsAlgClosed.splits _)
  rw [dg,mon.leadingCoeff,one_pow,one_mul] at e
  exact e.symm

/-- Inequality (6), with each root counted with multiplicity. -/
theorem lower (hm : 1 ≤ m) (F : ℤ[X]) (ne : F ≠ 0) (lt : F.natDegree < m) :
    1 ≤ ‖((P m).roots.map (fun z => (F.map (Int.castRingHom ℂ)).eval z)).prod‖ := by
  rw [product hm F,Int.coe_castRingHom,Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs (certificate hm F ne lt)

end TestRoots
end PadicSeparation
