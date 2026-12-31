import LampDimension.Moves

/-! # §5.2. Keeping a common partition index along a split word -/

open Finset
open scoped Classical
noncomputable section
namespace LampDimension
open Bernoulli

variable {ι : Type} [Fintype ι] {s D : ℕ} {ε : ℝ}
    {R : ι → Setoid W}

/-- The first line of (1) alone on one free orbit. -/
structure Protected (s D : ℕ) (ε : ℝ) (R : ι → Setoid W) : Prop where
  diam : ∀ i x y, (R i).r x y → short D (y*x⁻¹)
  majority : ∀ x, (1-ε)*Fintype.card ι ≤
    number (fun i => ∀ g, short s g → (R i).r x (g*x))

def rep (R : ι → Setoid W) (i : ι) (x : W) := (Quotient.mk (R i) x).out

namespace Protected
variable (h : Protected s D ε R)
include h

theorem displacement (i : ι) (x : W) : short D (x*(rep R i x)⁻¹) :=
  h.diam i _ _ (Quotient.exact (Quotient.out_eq (Quotient.mk (R i) x)))

theorem direct (x g : W) (hg : short s g) :
    (1-ε)*Fintype.card ι ≤ number (fun i => rep R i x = rep R i (g*x)) :=
  (h.majority x).trans (number_mono fun _ e => congrArg Quotient.out (Quotient.sound (e g hg)))

omit h in
theorem combine (x y z : W) (R : ι → Setoid W) :
    number (fun i => rep R i x = rep R i y) + number (fun i => rep R i y = rep R i z) ≤
      number (fun i => rep R i x = rep R i z) + Fintype.card ι := by
  have one : (Fintype.card ι : ℝ) = ∑ _ : ι, (1:ℝ) := by simp
  rw [number_sum,number_sum,number_sum,one,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  split_ifs <;> first | norm_num1; done | grind

theorem path (l : ℕ) (x g : W) (hg : short (s*l) g) :
    (1-l*ε)*Fintype.card ι ≤ number (fun i => rep R i x = rep R i (g*x)) := by
  induction l generalizing x g with
  | zero =>
    obtain ⟨w,hw,_,rfl⟩ := hg
    have a : w = [] := List.length_eq_zero_iff.mp (by simpa using hw)
    simp [a,number_sum]
  | succ l ih =>
    rw [Nat.mul_succ] at hg
    obtain ⟨a,b,ha,hb,rfl⟩ := split_word hg
    have u := ih (b*x) a ha
    have v := h.direct x b hb
    have e := combine x (b*x) (a*(b*x)) R
    rw [Nat.cast_succ,mul_assoc a b x]
    linarith

def marginal (R : ι → Setoid W) (j : ℕ) (x : W) :=
  ∑ i, cost j (x*(rep R i x)⁻¹)

omit h in
theorem marginal_nonneg (R : ι → Setoid W) (j : ℕ) (x : W) :
    0 ≤ marginal R j x := sum_nonneg fun _ _ => by unfold cost; positivity

theorem marginal_budget (k : ℕ) (x : W) :
    ∑ j ∈ range k, marginal R j x ≤ Fintype.card ι * (D : ℝ) := by
  unfold marginal
  rw [sum_comm]
  exact (sum_le_sum (s := univ) (fun i _ => cost_sum (h.displacement i x) k)).trans_eq
    (by simp)

theorem marginal_pair {l k : ℕ} (high : l*ε ≤ 1/2) (le : 3*k ≤ s*l+2)
    (x : W) {j : ℕ} (hj : j < k) :
    (k:ℝ) * ((Fintype.card ι : ℝ)/2) ≤
      marginal R j x + marginal R j (edit j k * x) := by
  let g := edit j k
  have shortg : short (s*l) g := by
    obtain ⟨w,b,ok,a⟩ := edit_cost j k
    exact ⟨w,by omega,ok,a⟩
  have same : (Fintype.card ι : ℝ)/2 ≤ number (fun i => rep R i x = rep R i (g*x)) := by
    apply le_trans _ (h.path l x g shortg)
    nlinarith [mul_le_mul_of_nonneg_right high (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]
  apply le_trans (mul_le_mul_of_nonneg_left same (Nat.cast_nonneg k))
  unfold marginal
  rw [number_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  split
  · rename_i e
    rw [mul_one,e,mul_assoc]
    exact edit_lower j k (x*(rep R i (g*x))⁻¹)
  · rw [mul_zero]
    unfold cost
    positivity

end Protected
end LampDimension
