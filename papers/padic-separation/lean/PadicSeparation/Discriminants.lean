import PadicSeparation.Upper
import PadicSeparation.Loss

/-! §§3–4. The discriminant supplies the local estimate at every scale. -/
noncomputable section
open Polynomial
namespace PadicSeparation
variable {p : ℕ} [hp : Fact p.Prime]

theorem discr_valuation {N : ℕ} {a : ℝ} (hn : 2 ≤ N)
    {F : ℤ[X]} (irr : Irreducible F) (d : 1 ≤ F.natDegree) (dn : F.natDegree ≤ N)
    (sm : M F ≤ bound a N) :
    ((↑F.discr : ℤ_[p]).valuation : ℝ) ≤ 2 * F.natDegree * loss p a N := by
  have pp : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have np : 0 < (F.natDegree:ℝ) := by exact_mod_cast (show 0 < F.natDegree from d)
  have lp := Real.logb_nonneg pp (M_ge irr.ne_zero)
  have le := Real.logb_le_logb_of_le pp np (Nat.cast_le.mpr dn)
  have m := Real.logb_le_logb_of_le pp (zero_lt_one.trans_le (M_ge irr.ne_zero)) sm
  have eq : Real.logb p ((N:ℝ)^a) = a * Real.logb p N := by
    rw [Real.logb,Real.log_rpow (by positivity),Real.logb,← mul_div_assoc]
  have b : Real.logb p ((N:ℝ)+1) ≤ Real.logb p 2 + Real.logb p N := by
    rw [← Real.logb_mul (by positivity) (by positivity)]
    apply Real.logb_le_logb_of_le pp (by positivity)
    linarith [show 2 ≤ (N:ℝ) by exact_mod_cast hn]
  rw [bound,Real.logb_mul (by positivity) (by positivity),eq] at m
  have sq : Real.logb p (Real.sqrt (N+1)) = Real.logb p ((N:ℝ)+1) / 2 := by
    rw [Real.logb,Real.log_sqrt (by positivity),Real.logb]
    ring
  rw [sq] at m
  unfold loss
  linarith [half_discr (p := p) irr d, mul_le_mul_of_nonneg_left le np.le,
    mul_le_mul_of_nonneg_left m np.le,mul_le_mul_of_nonneg_left b np.le]

theorem discriminants (p : ℕ) [Fact p.Prime] (a : ℝ) : Discriminants p a := by
  intro N hn F irr d dn sm x
  obtain ⟨t,h⟩ := integral_congruence irr d x
  exact ⟨↑F.discr,t,by exact_mod_cast discr_ne irr d,h,discr_valuation hn irr d dn sm⟩

theorem upper_outside {a τ : ℝ} {x : ℤ_[p]} (ha : 0 ≤ a) (ht : a+1 < τ)
    (out : x ∉ exceptional p a τ) : L a x ≤ ENNReal.ofReal (τ+a+1) :=
  proposition5 ha ht (discriminants p a) out

end PadicSeparation
