import LampQueries.Condition

/-! # §§3–4. From spectral estimates to the three deterministic obstructions -/
open Finset
open scoped Classical
noncomputable section
namespace LampQueries.Law
variable {α : Type} [Fintype α] {p : Law α} {n q : ℕ} {D : α → Sample}

theorem spectral.fixed (h : p.spectral n D) (hn : 2 ≤ n)
    (F : Finset W) (locality : ∀ i, (D i).val ⊆ F) :
    (n/2:ℝ)*Real.log (n/2) ≤ Real.log F.card :=
  h.project.fixed hn F fun i => locality i (anchor_mem _)

theorem spectral.radius (h : p.spectral n D) (hn : 2 ≤ n) (R : ℝ)
    (locality : ∀ i, ∀ x ∈ (D i).val, ∃ k, HasLength x k ∧ (k:ℝ) < R) :
    3*n*((n:ℝ)-1)/16 < R := by
  choose L len small using fun i => locality i _ (anchor_mem _)
  have ne : Nonempty α := by
    by_contra! e
    have a := p.total
    simp at a
  refine lt_of_le_of_lt (lemma5 hn h.project L len).2 ?_
  conv_rhs => rw [← p.avg_const R]
  exact sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
    mul_lt_mul_of_pos_left (small i) (p.pos i)

def hit (D : α → Sample) (J : Finset W) (i : α) := ∃ x ∈ (D i).val, x ∈ J

def energy (p : Law α) (D : α → Sample) (J : Finset W) (V : ℝ) (d : W → ℝ) :=
  2 * ∑ i, if ¬ hit D J i then (V*p.w i) * (∑ v ∈ (D i).val, d v) else 0

/-- The final part of Lemma 6 starting at the telescoped energy estimate. -/
theorem hit_bound (hq : 0 < q) {F : Finset W} {V : ℝ} (v : 0.99 ≤ V)
    (d : W → ℝ) (loc : ∀ i, (D i).val ⊆ F) (depth : ∀ i, (D i).val.card ≤ q)
    (tele : (V*p.prob (fun i => ¬ hit D (frequent q F d) i))^2 ≤
      q * p.energy D (frequent q F d) V d) :
    p.prob (fun i => ¬ hit D (frequent q F d) i) < 1/250 := by
  let J := frequent q F d
  have step : p.energy D J V d ≤ 2*q*threshold q*(V*p.prob (fun i => ¬ hit D J i)) := by
    unfold energy prob
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases e : hit D J i
    · simp [e]
    rw [ite_eq_left e,ite_eq_left e]
    have a : ∑ x ∈ (D i).val, d x ≤ (q:ℝ)*threshold q := by
      apply le_trans (b := ∑ _x ∈ (D i).val, threshold q)
      · refine sum_le_sum fun x hx => le_of_not_ge ?_
        exact fun l => e ⟨x,hx,mem_filter.mpr ⟨loc i hx,l⟩⟩
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (depth i)) (by unfold threshold; positivity)
    have vp : 0 < V := by linarith
    linarith [mul_le_mul_of_nonneg_left a (mul_pos vp (p.pos i)).le]
  have a := (miss_bound hq v tele step).2
  rwa [mul_div_cancel_left₀ _ (by linarith : V ≠ 0)] at a

theorem spectral.adaptive (h : p.spectral n D) (hn : 2 ≤ n) (hq : 0 < q)
    {F : Finset W} {V : ℝ} (v : 0.99 ≤ V) (d : W → ℝ)
    (d0 : ∀ x, 0 ≤ d x) (sum : ∑ x ∈ F, d x ≤ q)
    (loc : ∀ i, (D i).val ⊆ F) (depth : ∀ i, (D i).val.card ≤ q)
    (tele : (V*p.prob (fun i => ¬ hit D (frequent q F d) i))^2 ≤
      q * p.energy D (frequent q F d) V d) :
    ((n:ℝ)/2)^((n:ℝ)/2) ≤ 2^18*(q:ℝ)^4 := by
  have miss := hit_bound hq v d loc depth tele
  rw [p.complement] at miss
  have c := h.condition (hit D (frequent q F d)) (by linarith) (by linarith)
  apply adaptive_obstruction hn hq c _ (frequent_card hq F d d0 sum)
  · exact fun i => (shape_size _).trans_le (depth i.val)
  · exact fun i => shape_hits i.property

end LampQueries.Law
