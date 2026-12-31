import FiniteSeries.Divergence

/-! # Equations (1), (7) and (8). Real-valued forms of the integer thresholds -/

noncomputable section
namespace FiniteSeries.Paint
open Filter

def rate (f : ℕ → ℕ) (n : ℕ) : ℝ := (logStar (f n) : ℝ) / n

/-- For a nonnegative sequence, having arbitrarily late terms below
every positive real threshold is the zero lower-limit condition. -/
theorem ratio_real (f : ℕ → ℕ) : Ratio f ↔
    ∀ ε : ℝ, 0 < ε → ∀ m : ℕ, ∃ n ≥ m, 0 < n ∧ rate f n < ε := by
  constructor
  · intro h ε e m
    obtain ⟨p,b⟩ := exists_nat_one_div_lt e
    obtain ⟨n,q,z⟩ := h (p+1) (m+1)
    have p₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    refine ⟨n,by omega,by omega,lt_of_le_of_lt ?_ b⟩
    rw [rate,div_le_div_iff₀ p₀ (by positivity),one_mul,mul_comm]
    exact_mod_cast z
  intro h p m
  obtain ⟨n,l,v,t⟩ := h (1/(p+1)) (by positivity) m
  have q : (0 : ℝ) < n := by exact_mod_cast v
  rw [rate,div_lt_div_iff₀ q (by positivity),one_mul,mul_comm] at t
  have u : (p+1)*logStar (f n) < n := by exact_mod_cast t
  exact ⟨n,l,(Nat.mul_le_mul_right _ (Nat.le_succ p)).trans u.le⟩

theorem diverges_real {f : ℕ → ℕ} (h : Diverges f) : Tendsto (rate f) atTop atTop := by
  apply tendsto_atTop.2
  intro x
  obtain ⟨k,b⟩ := exists_nat_gt x
  obtain ⟨N,p⟩ := h k
  apply eventually_atTop.2
  refine ⟨N+1,fun n hn => b.le.trans ?_⟩
  have q : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [rate,le_div_iff₀ q]
  exact_mod_cast (p n (by omega)).le

#print axioms ratio_real
#print axioms diverges_real

end FiniteSeries.Paint
