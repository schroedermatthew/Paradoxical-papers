import LampQueries.Action
import Mathlib.Analysis.Complex.Basic

/-! # §2. Comparing the true observations along a lamp word -/
open MeasureTheory
open scoped Classical
noncomputable section
namespace LampQueries

def Defect (f : X → ℂ) (g : W) (z : ℂ) (d : ℝ) :=
  ν.real {x | f (act g x) ≠ z*f x} ≤ d

namespace Defect
variable {f : X → ℂ} {g h : W} {z w : ℂ} {d e : ℝ}

theorem mul (a : Defect f g z d) (b : Defect f h w e) :
    Defect f (g*h) (z*w) (d+e) := by
  let A := {x | f (act g x) ≠ z*f x}
  let B := {x | f (act h x) ≠ w*f x}
  have inc : {x | f (act (g*h) x) ≠ z*w*f x} ⊆ act h ⁻¹' A ∪ B := by
    intro x hx
    by_contra n
    have p : f (act g (act h x)) = z*f (act h x) :=
      not_not.mp (fun r => n (Or.inl r))
    have q : f (act h x) = w*f x := not_not.mp (fun r => n (Or.inr r))
    exact hx (by rw [move_mul,p,q,mul_assoc])
  exact (measureReal_mono inc).trans ((measureReal_union_le _ _).trans
    (add_le_add ((pull_le h A).trans a) b))

theorem inv (a : Defect f g z d) (nz : z ≠ 0) : Defect f g⁻¹ z⁻¹ d := by
  let A := {x | f (act g x) ≠ z*f x}
  refine le_trans (measureReal_mono ?_) ((pull_le g⁻¹ A).trans a)
  intro x hx e
  have h : f x = z * f (act g⁻¹ x) := by simpa [← move_mul] using e
  exact hx (by rw [h,inv_mul_cancel_left₀ nz])

theorem pow (a : Defect f g z d) (n : ℕ) : Defect f (g^n) (z^n) (n*d) := by
  induction n with
  | zero => simp [Defect]
  | succ n ih => simpa [pow_succ,add_mul] using ih.mul a

theorem lamp (ht : Defect f t z d) (ha : Defect f a 1 e) (nz : z ≠ 0) (j r : ℕ) :
    Defect f (lampMove j r) 1 (2*j*d+r*e) := by
  have b := ((ht.pow j).mul (ha.pow r)).mul ((ht.pow j).inv (pow_ne_zero _ nz))
  rw [lamp_word,one_pow,mul_one,mul_inv_cancel₀ (pow_ne_zero _ nz),
    show (j:ℝ)*d+r*e+j*d = 2*j*d+r*e by ring] at b
  exact b

theorem approx (a : Defect f g z d) {b : X → ℂ} (u : ν.real {x | b x ≠ f x} ≤ e) :
    Defect b g z (d+2*e) := by
  let B := {x | b x ≠ f x}
  have inc : {x | b (act g x) ≠ z*b x} ⊆
      {x | f (act g x) ≠ z*f x} ∪ (act g ⁻¹' B ∪ B) := by
    intro x hx
    by_contra n
    have p : f (act g x) = z*f x := not_not.mp (fun r => n (Or.inl r))
    have q : b (act g x) = f (act g x) := not_not.mp (fun r => n (Or.inr (Or.inl r)))
    have r : b x = f x := not_not.mp (fun r => n (Or.inr (Or.inr r)))
    exact hx (by rw [q,p,r])
  rw [two_mul]
  exact (measureReal_mono inc).trans ((measureReal_union_le _ _).trans
    (add_le_add a ((measureReal_union_le _ _).trans
      (add_le_add ((pull_le g B).trans u) u))))

end Defect
end LampQueries
