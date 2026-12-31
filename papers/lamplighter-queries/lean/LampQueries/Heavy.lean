import LampQueries.Fibers

/-! # §3. A single lamp, conditionally on any unaffected information -/
open Finset
open scoped Classical
noncomputable section
namespace LampQueries.Law
variable {α β : Type} [Fintype α] (p : Law α)

/-- Total variation at most 1/4 for the translated joint law, in event form.
The opposite sign is obtained by complementing the event. -/
def Shift (n : ℕ) (Y : α → β) (z : α → ℤ) :=
  ∀ r : ℕ, r < n → ∀ A : β → ℤ → Prop,
    p.prob (fun i => A (Y i) (z i)) ≤ p.prob (fun i => A (Y i) (z i+r)) + 1/4

def heavy (n : ℕ) (Y : α → β) (z : α → ℤ) (b : β) (k : ℤ) :=
  2 * p.mass Y b < n * p.mass (pair Y z) (b,k)

/-- Each conditioning fiber meets each translated value at most once.
The sum over heavy hits is bounded by half the mass times n. -/
theorem hits (n : ℕ) (Y : α → β) (z : α → ℤ) (i : α) :
    (∑ r ∈ range n, if p.heavy n Y z (Y i) (z i+r) then (1:ℝ) else 0) ≤
      (n/2 : ℝ) * (p.within Y (fun j => p.heavy n Y z (Y j) (z j)) (Y i) / p.mass Y (Y i)) := by
  let A := fun j => p.heavy n Y z (Y j) (z j)
  let R := (range n).filter fun r : ℕ => p.heavy n Y z (Y i) (z i+r)
  let v (r : ℕ) (j : α) := pair Y z j = (Y i,z i+r)
  have small : ∑ r ∈ R, p.prob (v r) ≤ p.within Y A (Y i) := by
    apply p.disjoint_bound
    · intro r h j e
      obtain ⟨b,c⟩ := Prod.mk.inj (show (Y j,z j) = (Y i,z i+r) from e)
      refine ⟨b,?_⟩
      unfold A
      rw [b,c]
      exact (mem_filter.mp h).2
    · intro k _ r _ j hk hr
      have a : (Y i,z i+k) = (Y i,z i+r) := hk.symm.trans hr
      have e := (Prod.mk.inj a).2
      omega
  have big : (∑ _r ∈ R, 2 * p.mass Y (Y i)) ≤ ∑ r ∈ R, (n:ℝ) * p.prob (v r) :=
    sum_le_sum fun _ h => le_of_lt (show 2 * p.mass Y (Y i) < _ from (mem_filter.mp h).2)
  conv_rhs at big => rw [← Finset.mul_sum]
  have b := big.trans (mul_le_mul_of_nonneg_left small (Nat.cast_nonneg n))
  rw [← sum_filter]
  change (∑ _r ∈ R, (1:ℝ)) ≤ (n/2:ℝ) * (p.within Y A (Y i) / p.mass Y (Y i))
  rw [← mul_div_assoc,le_div_iff₀ (p.mass_pos Y i)]
  simp only [sum_const,nsmul_eq_mul] at b ⊢
  linarith

variable {p} {n : ℕ} {Y : α → β} {z : α → ℤ}

theorem Shift.light (h : p.Shift n Y z) (pos : 0 < n) :
    p.prob (fun i => p.heavy n Y z (Y i) (z i)) ≤ 1/2 := by
  let A := fun j => p.heavy n Y z (Y j) (z j)
  let f (r : ℕ) (i : α) := if p.heavy n Y z (Y i) (z i+r) then (1:ℝ) else 0
  have lower : (∑ _r ∈ range n, p.prob A) ≤ ∑ r ∈ range n, (p.avg (f r) + 1/4) := by
    apply sum_le_sum
    intro r hr
    have a := h r (mem_range.mp hr) (p.heavy n Y z)
    rw [← p.avg_event (fun i => p.heavy n Y z (Y i) (z i+r))] at a
    exact a
  have upper : p.avg (fun i => ∑ r ∈ range n, f r i) ≤
      p.avg (fun i => (n/2:ℝ) * (p.within Y A (Y i) / p.mass Y (Y i))) :=
    p.mono (p.hits n Y z)
  rw [p.avg_sum, p.avg_scale,p.total_probability] at upper
  rw [sum_add_distrib] at lower
  simp only [sum_const,card_range,nsmul_eq_mul] at lower
  change p.prob A ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity)
  linarith

theorem Shift.information (h : p.Shift n Y z) (pos : 2 ≤ n) :
    (1/2:ℝ)*Real.log (n/2) ≤ p.gain (pair Y z) Y := by
  let A := fun i => p.heavy n Y z (Y i) (z i)
  have hn : (2:ℝ) ≤ n := by exact_mod_cast pos
  have lb : (1/2:ℝ) ≤ p.prob (fun i => ¬ A i) := by
    rw [p.complement A]
    linarith [show p.prob A ≤ 1/2 from h.light (by omega)]
  have logpos : 0 ≤ Real.log (n/2) := Real.log_nonneg (by linarith)
  rw [mul_comm]
  apply le_trans (mul_le_mul_of_nonneg_left lb logpos)
  rw [← p.avg_event,← p.avg_scale]
  apply p.mono
  intro i
  have a := p.mass_pos Y i
  have b := p.mass_pos (pair Y z) i
  by_cases e : A i
  · rw [ite_eq_right (not_not.mpr e),mul_zero]
    exact sub_nonneg.mpr (Real.log_le_log b (p.mass_refine _ _ (fun _ _ e => congrArg Prod.fst e) i))
  rw [ite_eq_left e,mul_one,← Real.log_div a.ne' b.ne']
  apply Real.log_le_log (by linarith)
  rw [le_div_iff₀ b]
  have he : n * p.mass (pair Y z) (pair Y z i) ≤ 2*p.mass Y (Y i) := le_of_not_gt e
  linarith

end LampQueries.Law
