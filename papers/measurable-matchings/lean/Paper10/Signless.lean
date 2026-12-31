import Paper10.Laplacian
import Paper10.Paths

/-!
# Paper 10: the signless Laplacian (Section 10.3)

`sumAt G g x` is the sum `B g (x)` of the values of an edge function at the edges of `x`, and `endSum p (x, y) = p x + p y` is `B* p`. The
composition `B B*` is the signless Laplacian `Q = 2 d I - Δ`. The norm of a symmetric edge function `g` is `‖g‖_E² = ½ ∫ ∑ g (x, y)² dμ`,
which is half the integral of `g²` for the edge measure.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} {G : SimpleGraph X} {d : ℕ}

/-- The operator `B`: the sum of the values of an edge function at the edges of `x`. -/
noncomputable def sumAt (G : SimpleGraph X) (g : X × X → ℝ) (x : X) : ℝ := ∑' y : G.neighborSet x, g (x, y)

/-- The adjoint operator `B*`. -/
def endSum (p : X → ℝ) (e : X × X) : ℝ := p e.1 + p e.2

/-- The signless Laplacian `Q`. -/
noncomputable def signless (G : SimpleGraph X) (f : X → ℝ) (x : X) : ℝ := deg G x * f x + ∑' y : G.neighborSet x, f y

/-- The operator `Q` is `B B*`. -/
theorem sumAt_endSum (hfin : ∀ x, (G.neighborSet x).Finite) (f : X → ℝ) : sumAt G (endSum f) = signless G f := by
  funext x
  have := (hfin x).to_subtype
  have := Fintype.ofFinite (G.neighborSet x)
  rw [sumAt, signless, tsum_fintype, tsum_fintype]
  simp only [endSum]
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, deg, ncard_eq_toFinset_card', Set.toFinset_card, Finset.card_univ]

/-- The operator `Q` is `2 d I - Δ`. -/
theorem signless_eq (hreg : ∀ x, deg G x = d) (f : X → ℝ) (x : X) : signless G f x = 2 * d * f x - lap G f x := by
  rw [signless, lap, hreg]; ring

variable [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} [MeasurableEq X] [IsFiniteMeasure μ]

section

variable (hG : R.IsGraph G) (hreg : ∀ x, deg G x = d)
include hreg

theorem memLp_endSum {f : X → ℝ} (hf : MemLp f 2 μ) : MemLp (endSum f) 2 (edgeMeasure hG) :=
  (memLp_fst hG hreg hf).add (memLp_snd hG hreg hf)

/-- **The adjoint.** For a symmetric square-integrable edge function `g` and a square-integrable function `p` the inner product of `g` and
`B* p` for the norm of the edge functions is `⟨B g, p⟩`. -/
theorem adjoint {g : X × X → ℝ} (hg : MemLp g 2 (edgeMeasure hG)) (hsymm : ∀ᵐ e ∂edgeMeasure hG, g e.swap = g e) {p : X → ℝ}
    (hp : MemLp p 2 μ) : (∫ e, g e * endSum p e ∂edgeMeasure hG) / 2 = ∫ x, sumAt G g x * p x ∂μ := by
  have h1 : Integrable (fun e : X × X => g e * p e.1) (edgeMeasure hG) := hg.integrable_mul (memLp_fst hG hreg hp)
  have h2 : Integrable (fun e : X × X => g e * p e.2) (edgeMeasure hG) := hg.integrable_mul (memLp_snd hG hreg hp)
  have h3 : ∫ e, g e * p e.2 ∂edgeMeasure hG = ∫ e, g e * p e.1 ∂edgeMeasure hG := by
    rw [← integral_swap hG hreg (g := fun e => g e * p e.1)]
    refine integral_congr_ae ?_
    filter_upwards [hsymm] with e he
    rw [he]; rfl
  have h4 : ∫ e, g e * endSum p e ∂edgeMeasure hG = 2 * ∫ e, g e * p e.1 ∂edgeMeasure hG := by
    have h5 : ∀ e, g e * endSum p e = g e * p e.1 + g e * p e.2 := fun e => by rw [endSum]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall h5), integral_add h1 h2, h3]; ring
  rw [h4, mul_div_cancel_left₀ _ two_ne_zero, integral_edge hG hreg h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [sumAt]
  rw [← tsum_mul_right]

/-- The integral `⟨Q f, f⟩` is the square of the norm of `B* f`. -/
theorem signless_inner {f : X → ℝ} (hf : MemLp f 2 μ) :
    ∫ x, signless G f x * f x ∂μ = (∫ e, endSum f e ^ 2 ∂edgeMeasure hG) / 2 := by
  rw [← sumAt_endSum hG.finite, ← adjoint hG hreg (memLp_endSum hG hreg hf) (Filter.Eventually.of_forall fun e => add_comm _ _) hf]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun e => (sq _).symm)

/-- For the absolute value of `f` the norm of `B* |f|` is at most `√(2 d) ‖f‖`. -/
theorem endSum_abs_le {f : X → ℝ} (hf : MemLp f 2 μ) :
    (∫ e, endSum (fun x => |f x|) e ^ 2 ∂edgeMeasure hG) / 2 ≤ 2 * d * ∫ x, f x ^ 2 ∂μ := by
  have h1 := (memLp_fst hG hreg hf).integrable_sq
  have h2 := (memLp_snd hG hreg hf).integrable_sq
  have h3 : ∫ e, endSum (fun x => |f x|) e ^ 2 ∂edgeMeasure hG ≤ ∫ e, (2 * f e.1 ^ 2 + 2 * f e.2 ^ 2) ∂edgeMeasure hG := by
    refine integral_mono (memLp_endSum hG hreg hf.abs).integrable_sq ((h1.const_mul 2).add (h2.const_mul 2)) fun e => ?_
    simp only [endSum]
    rw [← sq_abs (f e.1), ← sq_abs (f e.2)]
    nlinarith [sq_nonneg (|f e.1| - |f e.2|)]
  rw [integral_add (h1.const_mul 2) (h2.const_mul 2), integral_const_mul, integral_const_mul, integral_sq_fst hG hreg hf,
    integral_sq_snd hG hreg hf] at h3
  linarith

/-- The function `B* f` depends only on the class of `f`. -/
theorem endSum_congr {f g : X → ℝ} (h : f =ᵐ[μ] g) : endSum f =ᵐ[edgeMeasure hG] endSum g := by
  have k1 : ∀ᵐ e ∂edgeMeasure hG, f e.1 = g e.1 := by
    refine ae_of_ae_map (f := Prod.fst) (p := fun x => f x = g x) measurable_fst.aemeasurable ?_
    rw [map_fst_edge hG hreg]; exact Measure.ae_smul_measure h _
  have k2 : ∀ᵐ e ∂edgeMeasure hG, f e.2 = g e.2 := by
    refine ae_of_ae_map (f := Prod.snd) (p := fun x => f x = g x) measurable_snd.aemeasurable ?_
    rw [map_snd_edge hG hreg]; exact Measure.ae_smul_measure h _
  filter_upwards [k1, k2] with e h4 h5
  rw [endSum, endSum, h4, h5]

/-- The Cauchy–Schwarz inequality for the edge measure. -/
theorem integral_mul_sq_le {u v : X × X → ℝ} (hu : MemLp u 2 (edgeMeasure hG)) (hv : MemLp v 2 (edgeMeasure hG)) :
    (∫ e, u e * v e ∂edgeMeasure hG) ^ 2 ≤ (∫ e, u e ^ 2 ∂edgeMeasure hG) * ∫ e, v e ^ 2 ∂edgeMeasure hG := by
  have huv : Integrable (fun e => u e * v e) (edgeMeasure hG) := hu.integrable_mul hv
  have h1 : ∀ s : ℝ, 0 ≤ (∫ e, u e ^ 2 ∂edgeMeasure hG) * (s * s) + (2 * ∫ e, u e * v e ∂edgeMeasure hG) * s +
      ∫ e, v e ^ 2 ∂edgeMeasure hG := fun s => by
    have h2 : 0 ≤ ∫ e, (s * u e + v e) ^ 2 ∂edgeMeasure hG := integral_nonneg fun e => sq_nonneg _
    have h3 : ∀ e, (s * u e + v e) ^ 2 = s * s * u e ^ 2 + (2 * s * (u e * v e) + v e ^ 2) := fun e => by ring
    have h4 : Integrable (fun e => 2 * s * (u e * v e) + v e ^ 2) (edgeMeasure hG) := (huv.const_mul _).add hv.integrable_sq
    rw [integral_congr_ae (Filter.Eventually.of_forall h3), integral_add (hu.integrable_sq.const_mul _) h4,
      integral_add (huv.const_mul _) hv.integrable_sq, integral_const_mul, integral_const_mul] at h2
    linarith
  have h2 := discrim_le_zero h1
  rw [discrim] at h2
  nlinarith

end

open Classical in
/-- The indicator function of the edges of a matching. -/
noncomputable def edgeInd (m : X → X) (e : X × X) : ℝ := if m e.1 = e.2 then 1 else 0

omit [IsFiniteMeasure μ] in
/-- **Matchings give zero sums.** For a Borel matching that covers almost every vertex the function `1_M - 1 / d` has the sum zero at
almost every vertex, and for `d ≥ 2` it has no zeros. -/
theorem sumAt_matching (hG : R.IsGraph G) (hreg : ∀ x, deg G x = d) (hd : 2 ≤ d) {m : X → X} (hm : IsMatching G m)
    (hcov : ∀ᵐ x ∂μ, m x ≠ x) : (∀ᵐ x ∂μ, sumAt G (fun e => edgeInd m e - 1 / d) x = 0) ∧ ∀ e : X × X, edgeInd m e - 1 / d ≠ 0 := by
  classical
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  constructor
  · filter_upwards [hcov] with x hx
    have hfin : (G.neighborSet x).Finite := hG.finite x
    have h1 : sumAt G (fun e => edgeInd m e - 1 / d) x = ∑ y ∈ hfin.toFinset, ((if m x = y then 1 else 0) - 1 / d : ℝ) := by
      rw [sumAt]
      conv_lhs => rw [← hfin.coe_toFinset]
      exact Finset.tsum_subtype' _ fun y => ((if m x = y then 1 else 0) - 1 / d : ℝ)
    have h2 : (G.neighborSet x).ncard = d := hreg x
    rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left (hfin.mem_toFinset.2 (hm.adj x hx)), Finset.sum_const, nsmul_eq_mul,
      ← ncard_eq_toFinset_card _ hfin, h2]
    field_simp; ring
  · intro e
    have h1 : (1 : ℝ) / d ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd'
    have h2 : (0 : ℝ) < 1 / d := by positivity
    rw [edgeInd]
    split_ifs
    · linarith
    · linarith

end Paper10
