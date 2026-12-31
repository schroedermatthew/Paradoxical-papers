import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith

/-! §2. Counting the integral records of sizes. Divide each deficit
by U. The sum of the quotients is at most h. -/
open Finset
open scoped Classical
noncomputable section
namespace PadicSeparation
variable {h U : ℕ}

abbrev Records (h U : ℕ) := (Fin h → Fin U) ×
  ↥((univ : Finset (Option (Fin h))).finsuppAntidiag h)

theorem records_card (h U : ℕ) : Fintype.card (Records h U) ≤ (4*U)^h := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe,
    card_finsuppAntidiag_nat_eq_choose,card_univ,Fintype.card_option,Fintype.card_fin,
    show h+1+h-1=2*h by omega,mul_comm 4,mul_pow]
  apply Nat.mul_le_mul_left
  simpa only [pow_mul,show 2^2=4 from rfl] using Nat.choose_le_two_pow (2*h) h

def readRecord (z : Records h U) (i : Fin h) : ℤ :=
  U - ((z.2.val (some i):ℤ)*U + (z.1 i).val)

theorem encode_sizes (pos : 0 < U) (f : Fin h → ℤ) (high : ∀ i, f i ≤ U)
    (low : 0 ≤ ∑ i, f i) : ∃ z : Records h U, readRecord z = f := by
  let d i := ((U:ℤ) - f i).toNat
  have eq (i) : (d i : ℤ) = (U:ℤ) - f i := Int.toNat_of_nonneg (sub_nonneg.mpr (high i))
  have bd : ∑ i, d i ≤ h*U := by
    zify
    simp only [eq,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact sub_le_self _ low
  let q i := d i / U
  have ql : ∑ i, q i ≤ h := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [sum_mul]
    exact (sum_le_sum fun i _ => Nat.div_mul_le_self (d i) U).trans bd
  let r : Option (Fin h) → ℕ := fun o => o.elim (h-∑ i, q i) q
  let b := Finsupp.equivFunOnFinite.symm r
  have be (i) : b i = r i := congrFun (Finsupp.equivFunOnFinite.apply_symm_apply r) i
  have bm : b ∈ univ.finsuppAntidiag h := by
    rw [mem_finsuppAntidiag]
    exact ⟨by simp only [be,Fintype.sum_option,r,Option.elim_none,Option.elim_some,
      Nat.sub_add_cancel ql],subset_univ _⟩
  refine ⟨⟨fun i => ⟨d i%U,Nat.mod_lt _ pos⟩,⟨b,bm⟩⟩,?_⟩
  funext i
  simp only [readRecord,be,r,Option.elim_some,q]
  have m : d i / U * U + d i % U = d i := Nat.div_add_mod' _ _
  rw [← Nat.cast_mul,← Nat.cast_add,m,eq]
  omega

def exponent (x : ℝ) : ℤ := ⌈Real.logb 2 x⌉
def radius (j : ℤ) : ℝ := 2^(j:ℝ)

theorem exponent_bound {x : ℝ} (pos : 0 < x) :
    x ≤ radius (exponent x) ∧ radius (exponent x) ≤ 2*x := by
  have q : (1:ℝ) < 2 := by norm_num
  refine ⟨(Real.logb_le_iff_le_rpow q pos).mp (Int.le_ceil _),?_⟩
  have u := Real.rpow_le_rpow_of_exponent_le q.le (Int.ceil_lt_add_one (Real.logb 2 x)).le
  rw [add_comm,Real.rpow_add (by norm_num),Real.rpow_one,Real.rpow_logb (by norm_num) q.ne' pos] at u
  exact u

end PadicSeparation
