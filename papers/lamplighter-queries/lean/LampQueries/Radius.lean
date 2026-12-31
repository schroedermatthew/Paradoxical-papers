import LampQueries.Lamps

/-! # §3. The first moment of the lamps and Lemma 5 -/

open Finset
open scoped Classical
noncomputable section
namespace LampQueries
namespace Law
variable {α β : Type} [Fintype α] {p : Law α} {n : ℕ}
    {S : α → β} {H : α → ℤ} {Z : α → Lamps}

theorem Stable.small_ball (st : p.Stable n S H Z) {j : ℕ} (hj : j < n) :
    p.prob (fun i => 2 * |Z i j| < (n:ℤ)-1) ≤ 5/8 := by
  let r := n-1
  let A (k : ℤ) := 2*|k| < (n : ℤ)-1
  let B := fun i => A (Z i j)
  have a : p.prob B ≤ p.prob (fun i => A (Z i j + r)) + 1/4 :=
    (st.earlier hj) r (by unfold r; omega) (fun _ => A)
  have b : p.prob (fun i => A (Z i j + r)) ≤ p.prob (fun i => ¬ B i) := by
    apply p.prob_mono
    intro i h e
    unfold B A at e
    unfold A r at h
    have u := neg_le_abs (Z i j)
    have v := le_abs_self (Z i j + (↑(n-1:ℕ):ℤ))
    omega
  rw [p.complement] at b
  change p.prob B ≤ _
  linarith

theorem Stable.moment (st : p.Stable n S H Z) {j : ℕ} (hj : j < n) :
    3*((n : ℝ)-1)/16 ≤ p.avg (fun i => (↑|Z i j|:ℝ)) := by
  let B := fun i => 2 * |Z i j| < (n:ℤ)-1
  have a : 3/8 ≤ p.prob (fun i => ¬ B i) := by
    rw [p.complement]
    linarith [show p.prob B ≤ 5/8 from st.small_ball hj]
  have b : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have d := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr b)
  rw [← p.avg_event,← p.avg_scale] at d
  have e : p.avg (fun i => ((n : ℝ)-1)*(@ite ℝ (¬B i) (Classical.propDecidable _) 1 0)) ≤
      p.avg (fun i => (2:ℝ)*↑|Z i j|) := by
    apply p.mono
    intro i
    by_cases h : B i
    · simp only [h,not_true_eq_false,ite_false,mul_zero]
      positivity
    simp only [h,not_false_eq_true,ite_true,mul_one]
    exact_mod_cast (show (n : ℤ)-1 ≤ 2 * |Z i j| by exact le_of_not_gt h)
  rw [p.avg_scale 2] at e
  linarith only [d.trans e]

end Law

/-- Lemma 5 with a length function satisfying the lamp-move lower bound.
Only the first n lamps are tested. -/
theorem lemma5 {α β : Type} [Fintype α] {p : Law α}
    {n : ℕ} {S : α → β} {H : α → ℤ} {Z : α → Lamps} (hn : 2 ≤ n)
    (st : p.Stable n S H Z) (L : α → ℝ)
    (cost : ∀ i, ∑ j ∈ range n, (↑|Z i j|:ℝ) ≤ L i) :
    ((n : ℝ)/2) * Real.log (n/2) ≤ p.entropy S H Z ∧
      3*n*((n:ℝ)-1)/16 ≤ p.avg L := by
  refine ⟨st.information hn,?_⟩
  have h := p.mono cost
  rw [p.avg_sum (range n) (fun j i => (↑|Z i j|:ℝ))] at h
  have a := sum_le_sum (s := range n) (fun j hj => st.moment (mem_range.mp hj))
  rw [sum_const,card_range,nsmul_eq_mul] at a
  linarith

end LampQueries
