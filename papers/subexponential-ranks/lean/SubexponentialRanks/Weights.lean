import Paper10.FreeForest
import Paper10.Bernoulli

/-! # §6.2. The sharp adjacency estimate for the four-letter Cayley tree -/

open Set MeasureTheory Filter Paper10
open scoped Classical ENNReal symmDiff unitInterval
noncomputable section
namespace SubexponentialRanks.Shift

abbrev Γ := FreeGroup Bool
def S := letters Bool
theorem four : S.card = 4 := by simp [S,card_letters]

def w (s g : Γ) : ℝ := if (s*g).norm ≤ g.norm then Real.sqrt 3 / 2 else Real.sqrt 3 / 6

theorem positive (s g) : 0 ≤ w s g := by unfold w; split <;> positivity

theorem sum_w (g : Γ) : ∑ s ∈ S, w s g ≤ Real.sqrt 3 := by
  by_cases h : ∃ t ∈ S, (t*g).norm ≤ g.norm
  · obtain ⟨t,b,h⟩ := h
    rw [← Finset.add_sum_erase _ _ b]
    have e : ∑ s ∈ S.erase t, w s g = ∑ _s ∈ S.erase t, Real.sqrt 3 / 6 := by
      apply Finset.sum_congr rfl
      intro s hs
      obtain ⟨ne,a⟩ := Finset.mem_erase.mp hs
      exact ite_eq_right fun l => ne (letter_unique a b l h)
    rw [e,Finset.sum_const,Finset.card_erase_of_mem b,four,w,ite_eq_left h]
    norm_num
    linarith
  have eq : ∑ s ∈ S, w s g = ∑ _s ∈ S, Real.sqrt 3 / 6 :=
    Finset.sum_congr rfl fun s b => ite_eq_right (fun l => h ⟨s,b,l⟩)
  rw [eq,Finset.sum_const,four]
  norm_num
  linarith [Real.sqrt_nonneg 3]

theorem young (s : Γ) (g : Γ) (x y : ℝ) :
    x*y ≤ w s g * x^2 + w s⁻¹ (s*g) * y^2 := by
  have q := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have one (x y : ℝ) : x*y ≤ Real.sqrt 3/2 * x^2 + Real.sqrt 3/6 * y^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < Real.sqrt 3 by positivity)
    linarith only [sq_nonneg (Real.sqrt 3*x-y),congrArg (fun z => z * y^2) q,
      congrArg (fun z => z * x^2) q]
  unfold w
  rw [inv_mul_cancel_left]
  by_cases e : (s*g).norm ≤ g.norm
  · rw [ite_eq_left e]
    split
    · exact (one x y).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (by linarith [Real.sqrt_nonneg 3]) (sq_nonneg y)))
    exact one _ _
  rw [ite_eq_right e,ite_eq_left (le_of_not_ge e),add_comm,mul_comm x y]
  exact one _ _

theorem sharp (b : Γ → ℝ≥0∞) :
    ∑ s ∈ S, ∑' g, b g * b (s*g) ≤ ENNReal.ofReal (2*Real.sqrt 3) * ∑' g, b g ^ 2 := by
  by_cases hb : (∑' g, b g ^ 2) = ⊤
  · rw [hb, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  have fin (g) : b g ≠ ⊤ := by
    intro e
    have d := le_tsum (fun g => b g ^ 2) g
    rw [e, ENNReal.top_pow (by decide)] at d
    exact hb (top_unique d)
  let U (s g : Γ) := ENNReal.ofReal (w s g) * b g ^ 2
  let V (s) := ∑' g, U s g
  have bound (s) (_a : s ∈ S) : (∑' g, b g * b (s*g)) ≤ V s + V s⁻¹ := by
    unfold V
    rw [← (Equiv.mulLeft s).tsum_eq (U s⁻¹),← tsum_add]
    apply tsum_le_tsum
    intro g
    have h := ENNReal.ofReal_le_ofReal (young s g (b g).toReal (b (s*g)).toReal)
    rw [ENNReal.ofReal_add (mul_nonneg (positive _ _) (sq_nonneg _))
      (mul_nonneg (positive _ _) (sq_nonneg _)),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_mul (positive _ _),
      ENNReal.ofReal_mul (positive _ _),ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (fin _),
      ENNReal.ofReal_toReal (fin _)] at h
    exact h
  have inv (s : Γ) (a : s ∈ S) : s⁻¹ ∈ S := isGenerating_letters.inv_mem s a
  have same : ∑ s ∈ S, V s⁻¹ = ∑ s ∈ S, V s :=
    Finset.sum_bij (fun s _ => s⁻¹) inv (fun _ _ _ _ e => inv_injective e)
      (fun s h => ⟨s⁻¹,inv _ h,inv_inv _⟩) (fun _ _ => rfl)
  have l : ∑ s ∈ S, V s ≤ ENNReal.ofReal (Real.sqrt 3) * ∑' g, b g ^ 2 := by
    unfold V
    rw [← Summable.tsum_finsetSum (f := U) (fun _ _ => CompleteLattice.summable),
      ← ENNReal.tsum_mul_left]
    apply tsum_le_tsum
    intro g
    dsimp only [U]
    rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun i _ => positive _ _)]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (sum_w g)) zero_le
  refine (Finset.sum_le_sum bound).trans ?_
  rw [Finset.sum_add_distrib,same,two_mul,ENNReal.ofReal_add (by positivity) (by positivity),add_mul]
  exact add_le_add l l

end SubexponentialRanks.Shift
