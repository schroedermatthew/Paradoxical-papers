import PadicSeparation.PrecisionLimit

/-! Corollary 6. Apply the two estimates of Theorem 1 to ambient sets of units. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace PadicSeparation
variable {p : ℕ} [Fact p.Prime]

theorem precision_bound (u : ℤ_[p]ˣ) (h : L 1 u.val ≤ 4) :
    precisionRate u ≤ 8 := by
  rw [precision_limsup]
  exact (mul_le_mul_right h 2).trans (by norm_num)

theorem precision_dim {c : ℝ}
    (h : dimH {x : ℤ_[p] | ENNReal.ofReal (c/2) ≤ L 1 x} ≤
      ENNReal.ofReal ((1+1)/(c/2-1-1))) :
    dimH {x : ℤ_[p] | ∃ u : ℤ_[p]ˣ, u.val = x ∧ ENNReal.ofReal c ≤ precisionRate u} ≤
      ENNReal.ofReal (4/(c-4)) := by
  have id : (1+1)/(c/2-1-1) = 4/(c-4) := by
    rw [show c/2-1-1=(c-4)/2 by ring,div_div_eq_mul_div]
    norm_num
  rw [← id]
  refine le_trans (dimH_mono ?_) h
  rintro _ ⟨u,rfl,le⟩
  rw [precision_limsup,mul_comm] at le
  change ENNReal.ofReal (c/2) ≤ _
  rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_ofNat]
  exact (ENNReal.div_le_iff (by simp) (by simp)).mpr le

variable [MeasurableSpace ℤ_[p]] {μ : Measure ℤ_[p]}

theorem corollary6_of_estimates (h : Estimates μ) :
    (∀ᵐ x ∂μ, ∀ u : ℤ_[p]ˣ, u.val = x → precisionRate u ≤ 8) ∧
    ∀ c : ℝ, 8 < c →
      dimH {x : ℤ_[p] | ∃ u : ℤ_[p]ˣ, u.val = x ∧ ENNReal.ofReal c ≤ precisionRate u} ≤
        ENNReal.ofReal (4/(c-4)) := by
  constructor
  · filter_upwards [simultaneous_of_estimates h] with x hx
    rintro u rfl
    apply precision_bound
    have le := (hx 1 zero_le_one).2
    norm_num at le
    exact le
  · intro c hc
    exact precision_dim (dimension_of_estimates h zero_le_one (by linarith))

end PadicSeparation
