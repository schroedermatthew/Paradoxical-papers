import Paper7.RecurrentPatchOld

/-! # Paper 7 §7.2. Summing the incidence bounds without division -/

noncomputable section
open Set Function Classical
namespace Paper7.Recurrent.Game.Values.Charges

/-- Index j denotes the first higher level j+1. Level zero is always
an older level. Only the first higher level can receive the chosen
arrivals. Every higher departure retains its own dyadic denominator. -/
theorem collect {j m : ℕ} (hm : j+1 ≤ m) (f S c : ℕ → ℤ) (N W k A : ℤ)
    (low : ∀ i < j+1, -f i ≤ N * S i * W)
    (high : ∀ l ≥ j, f (l+1) = (if l = j then A else 0) - c l)
    (zero : ∀ l < j, c l = 0)
    (limit : (∑ i ∈ Finset.range (m+1), f i) ≤ k*N) :
    A ≤ k*N + ((∑ l ∈ Finset.range m, c l) +
      N * (∑ i ∈ Finset.range (j+1), S i) * W) := by
  let old := fun i => if i < j+1 then N * S i * W else 0
  let debit : ℕ → ℤ
    | 0 => 0
    | i+1 => c i
  have per (i : ℕ) : (if i = j+1 then A else 0) ≤ f i + (debit i + old i) := by
    by_cases h : i < j+1
    · have h₁ := low i h
      have h₂ : debit i = 0 := by
        cases i with
        | zero => rfl
        | succ i => exact zero _ (by omega)
      rw [h₂,ite_eq_right h.ne,show old i = _ from ite_eq_left h]
      omega
    cases i with
    | zero => omega
    | succ i =>
      rw [high i (by omega),show debit (i+1) = c i from rfl,
        show old (i+1) = 0 from ite_eq_right h]
      simp
  have sum := Finset.sum_le_sum (s := Finset.range (m+1)) (fun i _ => per i)
  have paid : (∑ i ∈ Finset.range (m+1), debit i) = ∑ l ∈ Finset.range m, c l := by
    rw [Finset.sum_range_succ']
    exact add_zero _
  have older : (∑ i ∈ Finset.range (m+1), old i) =
      N * (∑ i ∈ Finset.range (j+1), S i) * W := by
    rw [← Finset.sum_subset (s₁ := Finset.range (j+1)) (Finset.range_mono (by omega :
      j+1 ≤ m+1)) (show ∀ i ∈ Finset.range (m+1), i ∉ Finset.range (j+1) → old i = 0 from by
        intro i _ hi
        exact ite_eq_right (mt Finset.mem_range.mpr hi)),
      Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi)
  rw [Finset.sum_ite_eq',ite_eq_left (Finset.mem_range.mpr (by omega : j+1 < m+1)),
    Finset.sum_add_distrib,Finset.sum_add_distrib,paid,older] at sum
  omega

end Paper7.Recurrent.Game.Values.Charges