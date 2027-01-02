import Weiss.Vary.Critical

/-! # Symmetry and stationarity from the global name directions -/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset Real
open FOne (Vec Skew jump tangent)

namespace Weiss.Vary

variable {V : Type*} [Fintype V] {n m L : ℕ} {P : ℝ} {N : V → Finset V} {ext : V → Vec L}
  {bd : V → Prop} {A : V → Chart m L} {u r : V → Vec L} {a : V → V → Vec L} {w : V → ℝ}

variable {Q : V → V → Vec L}

def FirstOrder (n : ℕ) (bd : V → Prop) (A : V → Chart m L) (u : V → Vec L)
    (w : V → ℝ) (Q : V → V → Vec L) : Prop :=
  ∀ j f l, (∀ x, bd x → f x = 0) → Skew l → (∑ x, dRow n A u w Q j f l x) = 0

namespace FirstOrder

variable (h : FirstOrder n bd A u w Q)
include h

theorem sym (x y : V) (i : Fin L) : Q x y i = Q y x i := by
  let e (p q : V) (k : Fin L) : ℝ :=
    if p = x then if q = y then if k = i then 1 else 0 else 0 else 0
  let l (p q : V) (k : Fin L) := e p q k - e q p k
  have hl : Skew l := fun p q k => by dsimp [l]; ring
  have hh := h i (fun _ => 0) l (fun _ _ => rfl) hl
  simp only [dRow, tangent, sub_self, mul_zero, ite_self, zero_add, l,
    mul_sub, sum_sub_distrib] at hh
  simpa [e, mul_ite, sum_ite_irrel, sub_eq_zero] using hh

theorem grad (x : V) (hb : ¬bd x) (i : Fin L) :
    w x * slope n (A x) (u x) i + (∑ y, Q x y i * (2 * jump u x y i)) = 0 := by
  let f (p : V) : ℝ := if p = x then 1 else 0
  have hf : ∀ p, bd p → f p = 0 := by
    intro p hp; exact if_neg (by rintro rfl; contradiction)
  let g (p q : V) := Q p q i * jump u p q i
  have hg (p q : V) : g q p = -g p q := by unfold g jump; rw [h.sym q p]; ring
  have hh := h i f (fun _ _ _ => 0) hf (fun _ _ _ => neg_zero.symm)
  have he (p : V) :
      dRow n A u w Q i f (fun _ _ _ => 0) p =
        w p * slope n (A p) (u p) i * f p +
        ((∑ q, g p q * f p) - ∑ q, g p q * f q) := by
    unfold dRow
    rw [← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro q _
    simp [tangent, mul_ite, g]
    ring
  simp_rw [he] at hh
  have flip : (∑ p, ∑ q, g p q * f q) = -(∑ p, ∑ q, g p q * f p) := by
    rw [sum_comm]
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [hg, neg_mul]
  rw [sum_add_distrib, sum_sub_distrib, flip] at hh
  have hx : (∑ p, ∑ q, g p q * f p) = ∑ q, g x q := by
    simp [f, mul_ite, sum_ite_irrel]
  rw [hx] at hh
  have hxx : (∑ p, w p * slope n (A p) (u p) i * f p) =
      w x * slope n (A x) (u x) i := by simp [f, mul_ite]
  rw [hxx] at hh
  have hh' : (∑ y, Q x y i * (2 * jump u x y i)) = 2 * ∑ y, g x y := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by dsimp [g]; ring
  rw [hh']
  linarith

end FirstOrder

end Weiss.Vary
