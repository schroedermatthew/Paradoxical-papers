import Paper7.BarrierLaw

/-! # Paper 7, §12.2. Disjoint half-open intervals for the incident slots

The j-th copy of an interval of length w is placed at j*w. Two copies
belonging to different decompositions of the same larger interval have
matching points precisely when their placed coordinates agree. -/

noncomputable section
open Set Function Classical
namespace Paper7.Bundle

theorem partition_point {w : ℝ} (hw : 0 < w) {p : ℕ} {z : ℝ}
    (lo : 0 ≤ z) (hi : z < p*w) :
    ∃ j : ℕ, j < p ∧ ∃ t : ℝ, (0 ≤ t ∧ t < w) ∧ t + j*w = z := by
  let j := ⌊z / w⌋₊
  have a : (j:ℝ) * w ≤ z := (le_div_iff₀ hw).mp (Nat.floor_le (by positivity))
  have b : z < ((j:ℝ)+1) * w := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)
  have hj : (j:ℝ) < p := lt_of_mul_lt_mul_right (a.trans_lt hi) hw.le
  exact ⟨j,by exact_mod_cast hj,z-j*w,⟨by linarith,by linarith⟩,by ring⟩

theorem placed_lt {w t : ℝ} (ht : 0 ≤ t ∧ t < w) {j p : ℕ} (hj : j < p) :
    t + j*w < p*w := by
  have ha : (j:ℝ) + 1 ≤ p := by exact_mod_cast hj
  have hh := mul_le_mul_of_nonneg_right ha (ht.1.trans ht.2.le)
  linarith [ht.2]

theorem unique_point {w t u : ℝ} (ht : 0 ≤ t ∧ t < w) (hu : 0 ≤ u ∧ u < w)
    {j k : ℕ} (eq : t + j*w = u + k*w) : j = k ∧ t = u := by
  have h : j = k := by
    rcases lt_trichotomy j k with h|h|h
    · have := placed_lt ht h
      linarith [hu.1]
    · exact h
    · have := placed_lt hu h
      linarith [ht.1]
  subst k
  exact ⟨rfl,add_right_cancel eq⟩

end Paper7.Bundle
