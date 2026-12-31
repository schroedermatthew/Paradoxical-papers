import LampQueries.Payment

/-! # Corollary 2. Uniform constants for small positive defect -/
open scoped Classical
noncomputable section
namespace LampQueries.Asymptotic

def n (δ : ℝ) := ⌊1/(2048*δ)⌋₊
def logScale (δ : ℝ) := (1/δ)*Real.log (1/δ)

variable {δ b : ℝ}

theorem sizes (pos : 0 < δ) (small : δ ≤ 1/67108864) :
    4 ≤ n δ ∧ 1024 ≤ ((n δ:ℝ)/2) ∧ (1/δ) ≤ 4096*(n δ:ℝ) := by
  have a : 1/(2048*δ) < (n δ:ℝ)+1 := Nat.lt_floor_add_one _
  have c : 32768 ≤ 1/(2048*δ) := by rw [le_div_iff₀ (by positivity)]; linarith
  have e : (4:ℝ) ≤ n δ := by linarith
  exact ⟨by exact_mod_cast e,by linarith,by rw [show 1/(2048*δ) = (1/δ)/2048 by ring] at a; linarith⟩

theorem logs (pos : 0 < δ) (small : δ ≤ 1/67108864) :
    let x := (n δ:ℝ)/2
    0 ≤ Real.log 2 ∧ Real.log 2 ≤ Real.log x ∧
      logScale δ ≤ 16384*(x*Real.log x) := by
  let x := (n δ:ℝ)/2
  obtain ⟨_,a,c⟩ := sizes pos small
  change 1024 ≤ x at a
  have b := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have t : Real.log 2 ≤ Real.log x :=
    Real.log_le_log (by norm_num) (by linarith)
  refine ⟨b,t,?_⟩
  have d : 1/δ ≤ 8192*x := by unfold x; linarith
  have high : 67108864 ≤ 1/δ := by rw [le_div_iff₀ pos]; linarith
  have e : 1/δ ≤ x^2 := by
    have q : 8192 ≤ x := by linarith
    nlinarith
  have l := Real.log_le_log (by positivity) e
  rw [Real.log_pow,Nat.cast_ofNat] at l
  have u := Real.log_nonneg (show 1 ≤ 1/δ by linarith)
  unfold logScale
  exact (mul_le_mul d l u (by positivity)).trans_eq (by unfold x; ring)

theorem lower_radius (pos : 0 < δ) (small : δ ≤ 1/67108864) (r : radius (n δ) ≤ 1024*b) :
    (1/274877906944:ℝ)/δ^2 ≤ b := by
  obtain ⟨_,a,c⟩ := sizes pos small
  have t := pow_le_pow_left₀ (by positivity) c 2
  unfold radius at r
  have l : (n δ:ℝ)^2 ≤ 16*(1024*b) := by nlinarith
  rw [show (1/274877906944:ℝ)/δ^2 = (1/δ)^2/274877906944 by ring]
  linarith

theorem lower_query (pos : 0 < δ) (small : δ ≤ 1/67108864) (pb : 0 ≤ b)
    (h : ((n δ:ℝ)/2)^((n δ:ℝ)/2) ≤ 2^18*(↑(⌊1024*b⌋₊+1:ℕ):ℝ)^4) :
    logScale δ / 131072 ≤ Real.log (1+b) := by
  let x := (n δ:ℝ)/2
  have a : 1024 ≤ x := (sizes pos small).2.1
  have p : 0 < x := by linarith
  have s : ((⌊1024*b⌋₊+1:ℕ):ℝ) ≤ (2:ℝ)^10*(1+b) := by
    rw [Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ 1024*b by positivity)]
  have t : x^x ≤ 2^18*((2:ℝ)^10*(1+b))^4 := h.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) s _) (by norm_num))
  have l := Real.log_le_log (by positivity) t
  rw [Real.log_rpow p,Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow] at l
  norm_num at l
  obtain ⟨z,le,g⟩ := logs pos small
  change Real.log 2 ≤ Real.log x at le
  change logScale δ ≤ 16384*(x*Real.log x) at g
  linarith [mul_le_mul a le z p.le]

theorem upper_query (pos : 0 < δ) (small : δ ≤ 1/67108864)
    (b : ℕ) (h : Real.log b ≤ 48/δ * Real.log (2/δ)) :
    Real.log (1+(b:ℝ)) ≤ 97*logScale δ := by
  have e : 2 ≤ 1/δ := by rw [le_div_iff₀ pos]; linarith
  have a := Real.log_le_log (by norm_num : (0:ℝ) < 2) e
  have c := Real.log_nonneg (show 1 ≤ 1/δ by linarith)
  have g : Real.log 2 ≤ logScale δ := a.trans (le_mul_of_one_le_left c (by linarith))
  have pp : 0 ≤ logScale δ := mul_nonneg (by positivity) c
  by_cases z : b = 0
  · simpa [z] using (show 0 ≤ 97*logScale δ by positivity)
  have r : 1+(b:ℝ) ≤ 2*b := by linarith [show (1:ℝ) ≤ b by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z]
  refine (Real.log_le_log (by positivity) r).trans ?_
  rw [Real.log_mul (by norm_num) (by positivity)]
  rw [show 2/δ = 2*(1/δ) by ring,Real.log_mul (by norm_num) (by positivity)] at h
  have k := mul_le_mul_of_nonneg_left a (show 0 ≤ 1/δ by positivity)
  unfold logScale at g ⊢
  rw [show 48/δ = 48*(1/δ) by ring] at h
  linarith

end LampQueries.Asymptotic
