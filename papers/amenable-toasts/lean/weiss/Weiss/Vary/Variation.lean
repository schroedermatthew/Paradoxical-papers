import Weiss.Vary.Penalty
import Weiss.Vary.Critical
import FOne.VariationRows

/-! # First and second variations for the masked cost -/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset Real
open FOne (Vec levy Skew tangent acceleration)

namespace Weiss.Vary
open FOne (Jet)
open FOne.Variation (move moment_jet adjust shiftU shiftA cubic_min)

/-- `slope` and `curve` are the derivatives in the unit coordinate direction. -/
theorem heat_jet {m L : ℕ} (n : ℕ) (A : Chart m L) (u : Vec L) (j : Fin L) (z : ℝ) :
    Jet (fun v => heat n A (move u j z v)) (heat n A u)
      (slope n A u j * z) (curve n A u j * z ^ 2) := by
  unfold heat slope curve
  simp only [sum_mul]
  refine Jet.sum univ fun b _ => Jet.sum (range n) fun k _ => ?_
  refine adjust (((moment_jet A.val u j z b (k+1)).sq).div_const m) ?_ ?_ <;>
    simp only [Nat.cast_add, Nat.cast_one] <;> ring

variable {V : Type*} {m L : ℕ} {P : ℝ}

/-- The exterior term and the offset `r` stay fixed along the line. -/
theorem bill_jet [Fintype V] (hP : 0 < P) (N : V → Finset V) (A : V → Chart m L) (ext u r : V → Vec L)
    (a : V → V → Vec L) (j : Fin L) (f : V → ℝ) (l : V → V → Vec L) (x : V) (i : Fin L) :
    Jet (fun v => bill P N ext A (shiftU u j f v) r (shiftA a l v) x i)
      (bill P N ext A u r a x i)
      (∑ y, kernel P N A u r a x y i * tangent u j f l x y i)
      (∑ y, kernel P N A u r a x y i * acceleration P u j f l x y i) := by
  by_cases hi : i ∈ (A x).live
  · simp only [bill, kernel, if_pos hi]
    exact FOne.Variation.bill_jet hP (thin N A i) ext u r a j f l x i
  · simpa only [bill, kernel, if_neg hi, zero_mul, sum_const_zero] using Jet.const 0

variable [Fintype V]

/-- The two row formulas are the derivatives of the cost multiplied by
`w x`. Keep the derivatives themselves as witnesses, since `w x` may vanish. -/
theorem weighted_cost_jet (hP : 0 < P) (n : ℕ) (N : V → Finset V) (ext : V → Vec L)
    (A : V → Chart m L) (u r : V → Vec L) (a : V → V → Vec L) (w : V → ℝ)
    (j : Fin L) (f : V → ℝ) (l : V → V → Vec L) (x : V) :
    ∃ p q : ℝ,
      Jet (fun v => cost n P N ext A (shiftU u j f v) r (shiftA a l v) x)
        (cost n P N ext A u r a x) p q ∧
      w x * p = dRow n A u w (law P N A u r a w) j f l x ∧
      w x * q = ddRow n P A u w (law P N A u r a w) j f l x := by
  have hh := heat_jet n (A x) (u x) j (f x)
  have hb := Jet.sum univ (fun i _ => bill_jet hP N A ext u r a j f l x i)
  refine ⟨_, _, hh.add hb, ?_, ?_⟩
  · unfold dRow law
    rw [mul_add, sum_comm]
    simp only [mul_sum, mul_assoc]
  · unfold ddRow law
    rw [mul_add, sum_comm]
    simp only [mul_sum, mul_assoc]

/-- Vary coordinate `j` of `u` with velocity `f` and all of `a` with skew
velocity `l`, holding time and the offsets `r` fixed. -/
theorem Optimal.variation {V : Type*} [Fintype V] {n m L b : ℕ} {P s t : ℝ}
    {N : V → Finset V} {ext : V → Vec L} {bd : V → Prop} {A : V → Chart m L}
    {u r : V → Vec L} {a : V → V → Vec L} {d : V → ℝ}
    (op : Optimal n P N ext bd A b d s t u r a) (hP : 0 < P) (j : Fin L) (f : V → ℝ)
    (l : V → V → Vec L) (hf : ∀ x, bd x → f x = 0) (hl : Skew l) :
    let w := weight n P N ext bd A b d t u r a
    let Q := law P N A u r a w
    (∑ x, dRow n A u w Q j f l x) = 0 ∧
    ((∀ x, dRow n A u w Q j f l x = 0) → 0 ≤ ∑ x, ddRow n P A u w Q j f l x) := by
  intro w Q
  let F (x : V) (v : ℝ) :=
    excess n P N ext bd A b d t (shiftU u j f v) r (shiftA a l v) x
  let z := excess n P N ext bd A b d t u r a
  choose p q hc hd he using weighted_cost_jet hP n N ext A u r a w j f l
  have hj (x : V) : Jet (F x) (z x) (p x) (q x) := by
    simpa only [F, z, excess, sub_zero, add_zero] using
      ((hc x).sub (Jet.const (d x))).add (Jet.const (t * levy b (bd x)))
  refine cubic_min (c := s ^ 2 / 64 * t) hj hd he ?_
  change IsLocalMin
    (fun v => penalty n P N ext bd A b d s t (shiftU u j f v) r (shiftA a l v)) 0
  have hu0 : shiftU u j f 0 = u := by
    funext x i
    simp [shiftU, move]
  have ha0 : shiftA a l 0 = a := by
    funext x y i
    simp [shiftA]
  refine Filter.Eventually.of_forall fun v => ?_
  simp only [hu0, ha0]
  refine op.min t _ r _ op.time ?_ ?_
  · intro x hx
    funext i
    simp [shiftU, move, hf x hx]
  · intro x y i
    unfold shiftA
    rw [op.skew x y i, hl x y i]
    ring

end Weiss.Vary
