import FOne.VariationBill

/-! # Weighted row derivatives and the cubic penalty -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset

namespace FOne
namespace Variation

variable {V : Type*} [Fintype V] {m : ℕ} {P : ℝ}

/-- The two row formulas are the derivatives of the cost multiplied by
`w x`. Keep the derivatives themselves as witnesses, since `w x` may vanish. -/
theorem weighted_cost_jet (hP : 0 < P) (n : ℕ) (N : V → Finset V) (ext : V → Vec m)
    (A : V → Tests m) (u r : V → Vec m) (a : V → V → Vec m) (w : V → ℝ)
    (j : Fin m) (f : V → ℝ) (l : V → V → Vec m) (x : V) :
    ∃ p q : ℝ,
      Jet (fun v => cost n P N ext A (shiftU u j f v) r (shiftA a l v) x)
        (cost n P N ext A u r a x) p q ∧
      w x * p = dRow n A u w (law P N u r a w) j f l x ∧
      w x * q = ddRow n P A u w (law P N u r a w) j f l x := by
  have hh := heat_jet n (A x) (u x) j (f x)
  have hb := Jet.sum univ (fun i _ => bill_jet hP N ext u r a j f l x i)
  refine ⟨_, _, hh.add hb, ?_, ?_⟩
  · unfold dRow law
    rw [mul_add, sum_comm]
    simp only [mul_sum, mul_assoc]
  · unfold ddRow law
    rw [mul_add, sum_comm]
    simp only [mul_sum, mul_assoc]

/-- If the weighted first derivative vanishes, then either the positive
part or the first derivative itself vanishes. In both cases the extra term
from differentiating the cubic twice is zero. -/
private theorem cubic_extra_zero {z p : ℝ} (h : 3 * z ^ 2 * p = 0) :
    6 * z * p ^ 2 = 0 := by
  rcases mul_eq_zero.mp h with hw | hp
  · have hz := sq_eq_zero_iff.mp ((mul_eq_zero.mp hw).resolve_left (by norm_num))
    simp [hz]
  · simp [hp]

/-- At a minimum of the sum of positive-part cubes, the first derivative
sums to zero. If each row is stationary separately, the sum of the weighted
second derivatives is nonnegative. -/
theorem cubic_min {F : V → ℝ → ℝ} {z p q D E : V → ℝ} {c : ℝ}
    (h : ∀ x, Jet (F x) (z x) (p x) (q x))
    (hd : ∀ x, 3 * (max (z x) 0) ^ 2 * p x = D x)
    (he : ∀ x, 3 * (max (z x) 0) ^ 2 * q x = E x)
    (hmin : IsLocalMin (fun v => (∑ x, (max (F x v) 0) ^ 3) - c) 0) :
    (∑ x, D x) = 0 ∧ ((∀ x, D x = 0) → 0 ≤ ∑ x, E x) := by
  have ht := (Jet.sum univ (fun x _ => (h x).cube)).sub (Jet.const c)
  obtain ⟨hfirst, hsecond⟩ := ht.localMin hmin
  simp only [sub_zero, hd] at hfirst
  refine ⟨hfirst, fun hD => ?_⟩
  have hz (x : V) := cubic_extra_zero ((hd x).trans (hD x))
  simpa only [sub_zero, hz, zero_add, he] using hsecond

end Variation
end FOne
