import LampQueries.Lamps

/-! # §§3–4. Entropy versus the number of allowed positions per shape -/

open Finset
open scoped Classical
noncomputable section
namespace LampQueries.Law

variable {α β γ : Type} [Fintype α] (p : Law α)

theorem fiber_sum (X : α → γ) (x : γ) :
    (∑ i, if X i = x then p.w i / p.mass X (X i) else 0) ≤ 1 := by
  by_cases e : ∃ i, X i = x
  · obtain ⟨j,rfl⟩ := e
    have term (i : α) : (if X i = X j then p.w i / p.mass X (X i) else 0) =
        (if X i = X j then p.w i else 0) / p.mass X (X j) := by
      by_cases h : X i = X j <;> simp [h]
    simp_rw [term]
    rw [← sum_div]
    exact (div_self (p.mass_pos X j).ne').le
  · push Not at e
    simp [e]

def possibilities (X : α → γ) (Y : α → β) (b : β) :=
  (univ.filter (fun i => Y i = b)).image X

theorem fiber_count (X : α → γ) (Y : α → β) (b : β) :
    (∑ i, if Y i = b then p.w i / p.mass (pair Y X) (pair Y X i) else 0) ≤
      ((possibilities X Y b).card : ℝ) := by
  let T := possibilities X Y b
  have bound : (∑ x ∈ T, ∑ i, if pair Y X i = (b,x) then
      p.w i / p.mass (pair Y X) (pair Y X i) else 0) ≤ ∑ _x ∈ T, (1:ℝ) :=
    sum_le_sum fun x _ => by
      convert p.fiber_sum (pair Y X) (b,x) using 1
      exact sum_congr rfl fun i _ => by by_cases h : pair Y X i = (b,x) <;> simp [h]
  rw [sum_comm,sum_const,nsmul_eq_mul,mul_one] at bound
  apply le_trans _ bound
  apply sum_le_sum
  intro i _
  by_cases e : Y i = b
  · have hx : X i ∈ T := mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩
    rw [sum_eq_single_of_mem (X i) hx]
    · simp [pair,e]
    · intro x _ ne
      exact ite_eq_right fun h => ne (congrArg Prod.snd h).symm
  · simp [pair,e]

theorem ratio_count (X : α → γ) (Y : α → β) (K : ℕ)
    (bound : ∀ b, (possibilities X Y b).card ≤ K) :
    p.avg (fun i => p.mass Y (Y i) / p.mass (pair Y X) (pair Y X i)) ≤ K := by
  let W := pair Y X
  let c i := p.w i / p.mass W (W i)
  have term (i : α) : p.w i * (p.mass Y (Y i) / p.mass W (W i)) =
      ∑ j, p.w j * (if Y i = Y j then c i else 0) := by
    unfold mass prob
    rw [sum_div,Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    by_cases e : Y i = Y j
    · simp only [e,ite_true,c,mass,prob]
      ring
    · simp [e,Ne.symm e]
  unfold avg
  change (∑ i, p.w i * (p.mass Y (Y i) / p.mass W (W i))) ≤ _
  simp_rw [term]
  rw [sum_comm,← p.avg_const (K:ℝ)]
  apply sum_le_sum
  intro j _
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((p.fiber_count X Y (Y j)).trans
    (Nat.cast_le.mpr (bound _))) (p.pos j).le

/-- Shannon's log-cardinality bound conditional on Y. -/
theorem log_bound (X : α → γ) (Y : α → β) (K : ℕ) (pos : 0 < K)
    (bound : ∀ b, (possibilities X Y b).card ≤ K) :
    p.gain (pair Y X) Y ≤ Real.log K := by
  let W := pair Y X
  let R (i : α) := p.mass Y (Y i) / p.mass W (W i)
  have kp : 0 < (K : ℝ) := by positivity
  have small : p.avg (fun i => R i / K) ≤ 1 := by
    unfold avg
    simp_rw [← mul_div_assoc]
    rw [← sum_div,div_le_one kp]
    exact p.ratio_count X Y K bound
  have major : p.gain W Y ≤ p.avg (fun i => (R i / K - 1) + Real.log K) := by
    apply p.mono
    intro i
    have a := p.mass_pos Y i
    have b := p.mass_pos W i
    have c := div_pos a b
    have h := Real.log_le_sub_one_of_pos (div_pos c kp)
    rw [Real.log_div c.ne' kp.ne',Real.log_div a.ne' b.ne'] at h
    unfold R
    linarith
  rw [p.avg_add,p.avg_sub,p.avg_const,p.avg_const] at major
  change p.gain W Y ≤ _
  linarith

end LampQueries.Law
