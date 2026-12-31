import LampQueries.Variation

/-! # §4. The energy inequality for a resampling path -/
open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace LampQueries.Law

variable {β : Type} [Fintype β] (p : Law β)

theorem mean_sq (f : β → ℝ) : (p.avg f)^2 ≤ p.avg (fun i => f i ^ 2) := by
  have h : 0 ≤ p.avg (fun i => f i ^ 2 - 2*p.avg f * f i + p.avg f ^ 2) := by
    exact sum_nonneg fun i _ => mul_nonneg (p.pos i).le (by nlinarith [sq_nonneg (f i - p.avg f)])
  rw [p.avg_add,p.avg_const,p.avg_sub,p.avg_scale] at h
  linarith

def corr (f v : β → ℂ) := ∑ x, (p.w x : ℂ) * f x * conj (v x)

def work (v : ℕ → β → ℂ) (q : ℕ) :=
  ∑ i ∈ range q, p.avg fun x => ‖v i x - v (i+1) x‖^2

/-- The fresh bits and the original bits can be recorded on the same
finite probability space. The final state has zero correlation. -/
theorem telescope (f : β → ℂ) (v : ℕ → β → ℂ) (q : ℕ)
    (unit : ∀ x, ‖f x‖ = 1) (fresh : p.corr f (v q) = 0) :
    ‖p.corr f (v 0)‖^2 ≤ q*p.work v q := by
  let u := fun i x => ‖v i x - v (i+1) x‖
  have step (i : ℕ) : ‖p.corr f (v i) - p.corr f (v (i+1))‖ ≤ p.avg (u i) := by
    unfold corr avg
    rw [← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    refine sum_le_sum fun x _ => ?_
    rw [← mul_sub,← map_sub,norm_mul,norm_mul,unit,mul_one,Complex.norm_conj]
    simp [u,abs_of_pos (p.pos x)]
  let t := fun i => p.corr f (v i)
  have h : ‖p.corr f (v 0)‖ ≤ ∑ i ∈ range q, p.avg (u i) := by
    have a := (norm_sum_le (range q) (fun i => t i - t (i+1))).trans
      (sum_le_sum fun i _ => step i)
    rw [sum_range_sub' t q] at a
    simpa [t,fresh] using a
  refine (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h) |>.mpr h).trans ?_
  have a := sum_mul_sq_le_sq_mul_sq (range q) (fun _ => (1:ℝ)) (fun i => p.avg (u i))
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at a
  exact a.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => p.mean_sq (u i))
    (Nat.cast_nonneg _))

/-- A finite-depth obstruction under spectral, degree and resampling inputs.
The input work is expressed as the Walsh sum over the queried addresses. -/
theorem depth_bound {α : Type} [Fintype α] {w : Law α} {D : α → Sample} {n q : ℕ}
    (move : ∀ j : ℕ, j < n → ∀ r : ℕ, r < n → Nonempty (Expansion w D (lampMove j r)))
    (hn : 2 ≤ n) (hq : 0 < q) {F : Finset W} {V : ℝ} (variance : 0.99 ≤ V)
    (d : W → ℝ) (d0 : ∀ x, 0 ≤ d x) (sum : ∑ x ∈ F, d x ≤ q)
    (loc : ∀ i, (D i).val ⊆ F) (degree : ∀ i, (D i).val.card ≤ q)
    (f : β → ℂ) (v : ℕ → β → ℂ) (unit : ∀ x, ‖f x‖ = 1)
    (initial : ‖p.corr f (v 0)‖ = V*w.prob (fun i => ¬ hit D (frequent q F d) i))
    (fresh : p.corr f (v q) = 0) (changes : p.work v q = w.energy D (frequent q F d) V d) :
    ((n:ℝ)/2)^((n:ℝ)/2) ≤ 2^18*(q:ℝ)^4 := by
  refine (spectral_of_expansion move).adaptive hn hq variance d d0 sum loc degree ?_
  rw [← initial,← changes]
  exact p.telescope f v q unit fresh

end LampQueries.Law
