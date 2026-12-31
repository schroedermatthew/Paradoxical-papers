import ExceptionalSets.Dimension
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.SetTheory.Cardinal.Subfield

/-! # §1. Transcendence and the excluded p-adic points -/

noncomputable section
open Set Filter Topology LaurentPolynomial
open scoped Classical
namespace ExceptionalSets.Lamp
variable {p : ℕ} [hp : Fact p.Prime] {a : ℤ_[p]ˣ}

abbrev Poly := LaurentPolynomial ℤ

def value (a : ℤ_[p]ˣ) := LaurentPolynomial.eval₂ (algebraMap ℤ ℤ_[p]) a

/-- Clear the negative powers first, then use ordinary transcendence. -/
theorem inj (tr : Transcendental ℚ (a.val : ℚ_[p])) : Function.Injective (value a) := by
  have tz : Transcendental ℤ (a.val : ℚ_[p]) :=
    tr.restrictScalars (R := ℤ) Int.cast_injective
  have ta : Transcendental ℤ a.val :=
    (transcendental_algebraMap_iff (R := ℤ)
      (show Function.Injective (algebraMap ℤ_[p] ℚ_[p]) from Subtype.val_injective)).mp tz
  rw [injective_iff_map_eq_zero]
  intro f h
  obtain ⟨n,g,e⟩ := exists_T_pow f
  have zero : Polynomial.aeval a.val g = 0 := by
    rw [Polynomial.aeval_def,← LaurentPolynomial.eval₂_toLaurent (x := a),e,map_mul]
    exact mul_eq_zero_of_left h _
  have gz := (transcendental_iff.mp ta) g zero
  rw [gz,map_zero] at e
  apply (isUnit_T n).mul_left_inj.mp
  rw [zero_mul]
  exact e.symm

theorem order (tr : Transcendental ℚ (a.val : ℚ_[p])) {n : ℤ} (h : a^n = 1) : n = 0 := by
  have e : (T n : Poly) = T 0 := by
    apply inj tr
    rw [value,eval₂_T,eval₂_T,h,zpow_zero]
  have g := congrArg LaurentPolynomial.degree e
  simpa only [degree_T,WithBot.coe_inj] using g

/-- Q(a) is the smallest subfield containing a. -/
def generated (a : ℤ_[p]ˣ) := Subfield.closure {(a.val : ℚ_[p])}

def excluded (a : ℤ_[p]ˣ) := {x : ℤ_[p] | (x : ℚ_[p]) ∈ generated a}

theorem excluded_countable (a : ℤ_[p]ˣ) : (excluded a).Countable := by
  have h := Subfield.cardinalMk_closure_le_max {(a.val : ℚ_[p])}
  rw [Cardinal.mk_singleton,max_eq_right Cardinal.one_le_aleph0] at h
  have k : (generated a : Set ℚ_[p]).Countable :=
    countable_coe_iff.mp (Cardinal.mk_le_aleph0_iff.mp h)
  exact k.preimage (show Function.Injective (fun x : ℤ_[p] => (x : ℚ_[p])) from Subtype.val_injective)

theorem power_mem (a : ℤ_[p]ˣ) (n : ℤ) : ((a^n).val : ℚ_[p]) ∈ generated a := by
  have am : (a.val : ℚ_[p]) ∈ generated a := Subfield.subset_closure (mem_singleton _)
  let f := Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom
  change (f (a^n)).val ∈ generated a
  rw [map_zpow,Units.val_zpow_eq_zpow_val]
  exact (generated a).zpow_mem am _

theorem value_mem (a : ℤ_[p]ˣ) (f : Poly) : (value a f : ℚ_[p]) ∈ generated a := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g ih jh =>
    rw [map_add,PadicInt.coe_add]
    exact (generated a).add_mem ih jh
  | C_mul_T n k =>
    rw [value,map_mul,eval₂_C,eval₂_T,PadicInt.coe_mul]
    exact (generated a).mul_mem ((generated a).intCast_mem k) (power_mem a n)

theorem fixed {f : Poly} {n : ℤ} {x : ℤ_[p]}
    (tr : Transcendental ℚ (a.val : ℚ_[p])) (hx : x ∉ excluded a)
    (e : value a f + (a^n).val * x = x) : f = 0 ∧ n = 0 := by
  by_cases hn : a^n = 1
  · rw [hn,Units.val_one,one_mul,add_eq_right] at e
    exact ⟨inj tr (by rw [e,map_zero]),order tr hn⟩
  · exfalso
    apply hx
    have non : (1:ℚ_[p]) - (a^n).val ≠ 0 := by
      apply sub_ne_zero.mpr
      exact fun h => hn (Units.ext (Subtype.ext h.symm))
    have t : (x:ℚ_[p]) = value a f / (1 - ((a^n).val : ℚ_[p])) := by
      rw [eq_div_iff non,mul_sub,mul_one,mul_comm]
      have u := congrArg (fun y : ℤ_[p] => (y:ℚ_[p])) e
      exact sub_eq_of_eq_add u.symm
    change (x:ℚ_[p]) ∈ generated a
    rw [t]
    exact (generated a).div_mem (value_mem a f)
      ((generated a).sub_mem (generated a).one_mem (power_mem a n))

theorem dimension {S : Set ℤ_[p]} (a : ℤ_[p]ˣ) (h : dimH S = 1) :
    dimH (S \ excluded a) = 1 := dimH_remove h (excluded_countable a)

#print axioms fixed
#print axioms dimension
end ExceptionalSets.Lamp
