import FOne.Jet

/-! # Variation of the Fourier heat in one coordinate -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Real

namespace FOne
namespace Variation

variable {m : ℕ}

/-- Move just the coordinate `j` with speed `z` and line parameter `v`. -/
def move (u : Vec m) (j : Fin m) (z v : ℝ) (i : Fin m) : ℝ :=
  u i + v * (if i = j then z else 0)

theorem affine (x a : ℝ) : Jet (fun v => x + v * a) x a 0 := by
  simpa using (Jet.const x).add (Jet.id.mul (Jet.const a))

theorem adjust {F : ℝ → ℝ} {x a b c d : ℝ} (h : Jet F x a b)
    (ha : a = c) (hb : b = d) : Jet F x c d := by
  rwa [← ha, ← hb]

/-- Only the summand at `j` contributes to either derivative of the moment. -/
theorem moment_jet (A : Tests m) (u : Vec m) (j : Fin m) (z : ℝ) (b : Bool) (k : ℕ) :
    Jet (fun v => moment A (move u j z v) b k) (moment A u b k)
      (-(ind (A j b) * k * sin (k * u j)) * z)
      (-(ind (A j b) * (k : ℝ) ^ 2 * cos (k * u j)) * z ^ 2) := by
  have hterm (i : Fin m) :
      Jet (fun v => ind (A i b) * cos (k * move u j z v i)) (ind (A i b) * cos (k * u i))
        (if i = j then -(ind (A i b) * k * sin (k * u i)) * z else 0)
        (if i = j then -(ind (A i b) * (k : ℝ) ^ 2 * cos (k * u i)) * z ^ 2 else 0) := by
    have harg := (Jet.const (k : ℝ)).mul (affine (u i) (if i = j then z else 0))
    refine adjust ((Jet.const (ind (A i b))).mul harg.cos) ?_ ?_ <;> split <;> ring
  simpa only [moment, sum_ite_eq', mem_univ, if_true] using Jet.sum univ (fun i _ => hterm i)

/-- `slope` and `curve` are the derivatives in the unit coordinate direction. -/
theorem heat_jet (n : ℕ) (A : Tests m) (u : Vec m) (j : Fin m) (z : ℝ) :
    Jet (fun v => heat n A (move u j z v)) (heat n A u)
      (slope n A u j * z) (curve n A u j * z ^ 2) := by
  unfold heat slope curve
  simp only [sum_mul]
  refine Jet.sum univ fun b _ => Jet.sum (range n) fun k _ => ?_
  refine adjust (((moment_jet A u j z b (k+1)).sq).div_const m) ?_ ?_ <;>
    simp only [Nat.cast_add, Nat.cast_one] <;> ring

end Variation
end FOne
