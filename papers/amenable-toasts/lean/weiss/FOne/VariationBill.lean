import FOne.VariationHeat
import FOne.Bill

/-! # Variation of the exponential terms along a simultaneous line in u and a -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Real

namespace FOne
namespace Variation

variable {V : Type*} {m : ℕ} {P : ℝ}

def shiftU (u : V → Vec m) (j : Fin m) (f : V → ℝ) (v : ℝ) (x : V) : Vec m :=
  move (u x) j (f x) v

def shiftA (a l : V → V → Vec m) (v : ℝ) (x y : V) (i : Fin m) : ℝ :=
  a x y i + v * l x y i

/-- The unscaled exponent varies quadratically. The skew perturbation
contributes only to the first derivative. -/
theorem edge_jet (u r : V → Vec m) (a : V → V → Vec m)
    (j : Fin m) (f : V → ℝ) (l : V → V → Vec m) (x y : V) (i : Fin m) :
    Jet (fun v => (shiftU u j f v x i - shiftU u j f v y i) ^ 2 +
        shiftA a l v x y i - r x i)
      ((u x i - u y i) ^ 2 + a x y i - r x i)
      (tangent u j f l x y i) (if i = j then 2 * (f x - f y) ^ 2 else 0) := by
  have hxy := (affine (u x i) (if i = j then f x else 0)).sub
    (affine (u y i) (if i = j then f y else 0))
  refine adjust ((hxy.sq.add (affine (a x y i) (l x y i))).sub (Jet.const (r x i))) ?_ ?_
  · unfold tangent jump
    split <;> ring
  · split <;> ring

/-- Factoring out one copy of the rate leaves the tangent and acceleration
that occur in the two row formulas. -/
theorem kernel_jet (P : ℝ) (N : V → Finset V) (u r : V → Vec m) (a : V → V → Vec m)
    (j : Fin m) (f : V → ℝ) (l : V → V → Vec m) (x y : V) (i : Fin m) :
    Jet (fun v => kernel P N (shiftU u j f v) r (shiftA a l v) x y i)
      (kernel P N u r a x y i)
      (kernel P N u r a x y i * tangent u j f l x y i * rate P)
      (kernel P N u r a x y i * acceleration P u j f l x y i * rate P) := by
  by_cases hy : y ∈ N x
  · simp only [kernel, if_pos hy]
    have he := edge_jet u r a j f l x y i
    refine adjust ((Jet.const (rate P)).mul he).exp ?_ ?_
    · ring
    · unfold acceleration
      ring
  · simpa only [kernel, if_neg hy, zero_mul] using Jet.const 0

/-- The exterior term and the offset `r` stay fixed along the line. -/
theorem bill_jet [Fintype V] (hP : 0 < P) (N : V → Finset V) (ext u r : V → Vec m)
    (a : V → V → Vec m) (j : Fin m) (f : V → ℝ) (l : V → V → Vec m) (x : V) (i : Fin m) :
    Jet (fun v => bill P N ext (shiftU u j f v) r (shiftA a l v) x i)
      (bill P N ext u r a x i)
      (∑ y, kernel P N u r a x y i * tangent u j f l x y i)
      (∑ y, kernel P N u r a x y i * acceleration P u j f l x y i) := by
  have hsum := Jet.sum univ (fun y _ => kernel_jet P N u r a j f l x y i)
  have hnum := (Jet.const (ext x i * exp (-(rate P * r x i)))).add hsum
  simp only [bill, ← kernel_sum]
  refine adjust ((Jet.const (r x i)).add (hnum.div_const (rate P))) ?_ ?_ <;>
    rw [zero_add, zero_add, ← sum_mul, mul_div_cancel_right₀ _ (rate_pos hP).ne']

end Variation
end FOne
