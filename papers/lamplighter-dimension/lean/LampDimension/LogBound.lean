import LampDimension.Taper
import LampDimension.LinearLower

/-! # §5.3. Diameter versus number of arbitrary families -/
open Finset
open scoped Classical
noncomputable section
namespace LampDimension
open Bernoulli
variable {s b : ℕ} {D : ℝ} {ι : Type} [Fintype ι]

namespace Cover
variable (c : Cover s D W ι) [Nonempty ι]

theorem direct {x y : W} (pos : 0 < s) (move : short b (y*x⁻¹))
    (budget : 32*rate (Fintype.card ι)*b ≤ s) (order : c.Z y ≤ c.Z x) :
    c.distribution.kernel.tv x y ≤ 1/2 := by
  apply c.distribution.test_close
  intro f test
  unfold Assignment.avg
  rw [← sum_sub_distrib]
  apply (sum_le_sum (s := univ) fun i _ => c.per_family pos move budget order f test i).trans
  rw [sum_add_distrib,← Finset.mul_sum,c.distribution.total,sum_const,card_univ,nsmul_eq_mul]
  have m : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  field_simp
  linarith

theorem close (pos : 0 < s) (budget : 32*rate (Fintype.card ι)*b ≤ s) :
    c.distribution.kernel.close b (1/2) := by
  intro x g hg
  have near : short b (g*x*x⁻¹) := by simpa using hg
  rcases le_total (c.Z (g*x)) (c.Z x) with h|h
  · exact c.direct pos near budget h
  rw [Assignment.tv_comm]
  apply c.direct pos _ budget h
  simpa only [mul_inv_rev,inv_inv] using short_inverse near

include c in
theorem diameter (pos : 0 < s) (d : 0 ≤ D) :
    (1/600000:ℝ)*s^2 / rate (Fintype.card ι)^2 ≤ D+s/2 := by
  let L := rate (Fintype.card ι)
  have l : 0 < L := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (rate_min Fintype.card_pos)
  let b := ⌊(s:ℝ)/(32*L)⌋₊
  have budget : 32*L*b ≤ s := by
    rw [mul_comm,← le_div_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)
  have a := (Kernel.marginals (c.close pos budget)).quadratic (by norm_num) (by norm_num)
  rw [Nat.cast_add] at a
  have t : ((s/2:ℕ):ℝ)*2 ≤ s := by exact_mod_cast (show s/2*2 ≤ s by omega)
  have small : (b:ℝ)^2 ≤ 144*(D+s/2) := by linarith [Nat.floor_le d]
  have large : (s:ℝ)/L ≤ 32*(b+1) := by
    have h : (s:ℝ)/(32*L) < b+1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ (by positivity)] at h
    rw [div_le_iff₀ l]
    linarith
  have sq := pow_le_pow_left₀ (by positivity) large 2
  have unit : (1:ℝ) ≤ s := by exact_mod_cast pos
  change (1/600000:ℝ)*s^2 / L^2 ≤ D+s/2
  rw [mul_div_assoc,← div_pow]
  linarith [sq_nonneg ((b:ℝ)-1)]

end Cover

/-- Both lower bounds of Theorem B, with an explicit absolute constant. -/
theorem theoremB_lower {X : Type} [MulAction W X] (o : X)
    (free : ∀ g : W, g • o = o → g = 1) (c : Cover s D X ι)
    (pos : 0 < s) (d : 0 ≤ D) :
    (s+2)/3+1 ≤ Fintype.card ι ∧
      (1/600000:ℝ)*s^2 / Real.log (2*(Fintype.card ι:ℝ))^2 ≤ D+s/2 := by
  have : Nonempty ι := ⟨(c.full o).choose⟩
  exact ⟨theoremB_count o free c,(c.orbit o free).diameter pos d⟩

end LampDimension
