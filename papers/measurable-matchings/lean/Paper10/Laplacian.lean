import Paper10.EdgeMeasure
import Paper10.TheoremAa
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Paper 10: the Laplacian and the spectral gap (Section 9)

For a regular graph of degree `d` the Laplacian is `(Δ f)(x) = d f(x) - ∑ f(y)`, where the sum is over the neighbors `y` of `x`.
The integral `⟨Δ f, f⟩` is half the integral of `(f x - f y)²` over the edges (`lap_inner`). For `f = 1_A - μ(A)` it is the edge measure
of the cut between `A` and its complement. So a spectral gap implies edge expansion (`expands_of_gap`).
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} {G : SimpleGraph X} {d : ℕ} {c₀ : ℝ}

/-- The Laplacian. -/
noncomputable def lap (G : SimpleGraph X) (f : X → ℝ) (x : X) : ℝ := deg G x * f x - ∑' y : G.neighborSet x, f y

/-- `G` has a spectral gap with the constant `c₀`: `⟨Δ f, f⟩ ≥ c₀ ⟨f, f⟩` for all `f` in `L²(X, μ)` with integral zero. -/
def SpectralGap (μ : Measure X) (G : SimpleGraph X) (c₀ : ℝ) : Prop :=
  ∀ f : X → ℝ, MemLp f 2 μ → ∫ x, f x ∂μ = 0 → c₀ * ∫ x, f x ^ 2 ∂μ ≤ ∫ x, lap G f x * f x ∂μ

omit [MeasurableSpace X] in
theorem lap_eq (hfin : ∀ x, (G.neighborSet x).Finite) (f : X → ℝ) (x : X) : lap G f x = ∑' y : G.neighborSet x, (f x - f y) := by
  have := (hfin x).to_subtype
  have := Fintype.ofFinite (G.neighborSet x)
  rw [lap, tsum_fintype, tsum_fintype, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, deg, ncard_eq_toFinset_card',
    Set.toFinset_card, Finset.card_univ]

variable [MeasurableEq X] [IsFiniteMeasure μ]

section

variable (hG : R.IsGraph G) (hreg : ∀ x, deg G x = d) {f : X → ℝ} (hf : MemLp f 2 μ)
include hG hreg hf

/-- **The Dirichlet form.** The integral `⟨Δ f, f⟩` is half the integral of `(f x - f y)²` over the edges. -/
theorem lap_inner : ∫ x, lap G f x * f x ∂μ = (∫ e, (f e.1 - f e.2) ^ 2 ∂edgeMeasure hG) / 2 := by
  have h1 := memLp_fst hG hreg hf
  have h2 := memLp_snd hG hreg hf
  have h3 : ∀ x, lap G f x * f x = ∑' y : G.neighborSet x, (f x - f y) * f x := fun x => by rw [lap_eq hG.finite, tsum_mul_right]
  have h4 : Integrable (fun e : X × X => (f e.1 - f e.2) * f e.1) (edgeMeasure hG) := (h1.sub h2).integrable_mul h1
  have h5 : Integrable (fun e : X × X => (f e.2 - f e.1) * f e.2) (edgeMeasure hG) := (h2.sub h1).integrable_mul h2
  rw [integral_congr_ae (Filter.Eventually.of_forall h3), ← integral_edge hG hreg (g := fun e => (f e.1 - f e.2) * f e.1) h4]
  have h6 : ∫ e, (f e.2 - f e.1) * f e.2 ∂edgeMeasure hG = ∫ e, (f e.1 - f e.2) * f e.1 ∂edgeMeasure hG :=
    integral_swap hG hreg (g := fun e => (f e.1 - f e.2) * f e.1)
  have h7 : ∫ e, (f e.1 - f e.2) ^ 2 ∂edgeMeasure hG =
      ∫ e, (f e.1 - f e.2) * f e.1 ∂edgeMeasure hG + ∫ e, (f e.2 - f e.1) * f e.2 ∂edgeMeasure hG := by
    rw [← integral_add h4 h5]
    exact integral_congr_ae (Filter.Eventually.of_forall fun e => by ring)
  rw [h7, h6]; ring

theorem lap_inner_nonneg : 0 ≤ ∫ x, lap G f x * f x ∂μ := by
  rw [lap_inner hG hreg hf]
  exact div_nonneg (integral_nonneg fun e => sq_nonneg _) two_pos.le

/-- The Laplacian is bounded by `2 d`. -/
theorem lap_inner_le : ∫ x, lap G f x * f x ∂μ ≤ 2 * d * ∫ x, f x ^ 2 ∂μ := by
  have h1 := (memLp_fst hG hreg hf).integrable_sq
  have h2 := (memLp_snd hG hreg hf).integrable_sq
  have h3 : ∫ e, (f e.1 - f e.2) ^ 2 ∂edgeMeasure hG ≤ ∫ e, (2 * f e.1 ^ 2 + 2 * f e.2 ^ 2) ∂edgeMeasure hG := by
    refine integral_mono ((memLp_fst hG hreg hf).sub (memLp_snd hG hreg hf)).integrable_sq ((h1.const_mul 2).add (h2.const_mul 2)) fun e => ?_
    nlinarith [sq_nonneg (f e.1 + f e.2)]
  rw [integral_add (h1.const_mul 2) (h2.const_mul 2), integral_const_mul, integral_const_mul, integral_sq_fst hG hreg hf,
    integral_sq_snd hG hreg hf] at h3
  rw [lap_inner hG hreg hf]
  linarith

/-- Subtracting a constant from `f` does not change `⟨Δ f, f⟩`. -/
theorem lap_inner_sub_const (c : ℝ) :
    ∫ x, lap G (fun x => f x - c) x * (f x - c) ∂μ = ∫ x, lap G f x * f x ∂μ := by
  rw [lap_inner hG hreg (f := fun x => f x - c) (hf.sub (memLp_const c)), lap_inner hG hreg hf]
  congr 2
  funext e
  ring

end

/-- For `f = 1_A - μ(A)` the integral `⟨Δ f, f⟩` is the edge measure of the cut. -/
theorem lap_inner_indicator (hG : R.IsGraph G) (hreg : ∀ x, deg G x = d) {A : Set X} (hA : MeasurableSet A) (c : ℝ) :
    ∫ x, lap G (fun x => A.indicator 1 x - c) x * (A.indicator 1 x - c) ∂μ = (cut μ G A Aᶜ).toReal := by
  have hf : MemLp (A.indicator (1 : X → ℝ)) 2 μ := memLp_indicator_const 2 hA.nullMeasurableSet 1 (.inr (measure_ne_top μ A))
  rw [lap_inner_sub_const hG hreg hf, lap_inner hG hreg hf]
  have h1 : ∀ e : X × X, (A.indicator (1 : X → ℝ) e.1 - A.indicator 1 e.2) ^ 2 =
      (A ×ˢ Aᶜ).indicator (1 : X × X → ℝ) e + (Aᶜ ×ˢ A).indicator (1 : X × X → ℝ) e := by
    rintro ⟨x, y⟩
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy]
  have := isFiniteKernel_nb hG fun x => (hreg x).le
  have hν : IsFiniteMeasure (edgeMeasure hG) := by rw [edgeMeasure]; infer_instance
  have h2 : ∀ {B C : Set X}, MeasurableSet B → MeasurableSet C → ∫ e, (B ×ˢ C).indicator (1 : X × X → ℝ) e ∂edgeMeasure hG =
      (cut μ G B C).toReal := by
    intro B C hB hC
    rw [integral_indicator_one (hB.prod hC), measureReal_def, edgeMeasure, Measure.compProd_apply_prod hB hC, cut]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [nbKernel_apply, Measure.restrict_apply hC, inter_comm, Measure.count_apply ((hG.finite x).measurableSet.inter hC)]
  rw [integral_congr_ae (Filter.Eventually.of_forall h1), integral_add, h2 hA hA.compl, h2 hA.compl hA, cut_symm hG hA.compl hA]
  · ring
  · exact (integrable_const (1 : ℝ)).indicator (hA.prod hA.compl)
  · exact (integrable_const (1 : ℝ)).indicator (hA.compl.prod hA)

omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem integral_indicator_sub [IsProbabilityMeasure μ] {A : Set X} (hA : MeasurableSet A) :
    ∫ x, (A.indicator 1 x - μ.real A) ∂μ = 0 ∧ ∫ x, (A.indicator (1 : X → ℝ) x - μ.real A) ^ 2 ∂μ = μ.real A * μ.real Aᶜ := by
  have h1 : Integrable (A.indicator (1 : X → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hA
  constructor
  · rw [integral_sub h1 (integrable_const _), integral_indicator_one hA, integral_const, probReal_univ, one_smul, sub_self]
  · have h2 : ∀ x, (A.indicator (1 : X → ℝ) x - μ.real A) ^ 2 = (1 - 2 * μ.real A) * A.indicator 1 x + μ.real A ^ 2 := fun x => by
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]; simp only [Pi.one_apply]; ring
      · rw [indicator_of_notMem hx]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall h2), integral_add (h1.const_mul _) (integrable_const _), integral_const_mul,
      integral_indicator_one hA, integral_const, probReal_univ, one_smul, probReal_compl_eq_one_sub hA]
    ring

/-- **A spectral gap implies edge expansion.** -/
theorem expands_of_gap [IsProbabilityMeasure μ] (hG : R.IsGraph G) (hreg : ∀ x, deg G x = d) (hc₀ : 0 ≤ c₀) (h : SpectralGap μ G c₀) :
    Expands μ G c₀ := by
  intro A hA
  obtain ⟨h1, h2⟩ := integral_indicator_sub (μ := μ) hA
  have h3 := h (fun x => A.indicator 1 x - μ.real A)
    ((memLp_indicator_const 2 hA.nullMeasurableSet 1 (.inr (measure_ne_top μ A))).sub (memLp_const _)) h1
  rw [lap_inner_indicator hG hreg hA, h2] at h3
  have h4 : cut μ G A Aᶜ ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) (measure_ne_top μ A)) ?_
    rw [cut, ← setLIntegral_const]
    refine lintegral_mono fun x => ?_
    rw [← hreg x, ← encard_eq_deg hG]
    exact ENat.toENNReal_le.2 (encard_le_encard inter_subset_left)
  rw [← ENNReal.ofReal_toReal h4]
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h3)
  rw [ENNReal.ofReal_mul hc₀, ENNReal.ofReal_mul measureReal_nonneg, measureReal_def, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _), mul_assoc]

omit [MeasurableEq X] [IsFiniteMeasure μ] in
/-- **Regular graphs with a spectral gap.** A regular graph with a spectral gap that satisfies (2) has a Borel matching that covers almost
every vertex. -/
theorem gap_matching [StandardBorelSpace X] [IsProbabilityMeasure μ] {h : ℕ → PartialEquiv X X} (hG : IsGivenBy G μ h)
    (hfin : ∀ x, (G.neighborSet x).Finite) (hreg : ∀ x, deg G x = d) (hc₀ : 0 < c₀) (h1 : SpectralGap μ G c₀) {c : ℝ} (hc : c < 1)
    (h2 : StrictTutte μ G c) : ∃ m : X → X, IsMatching G m ∧ Measurable m ∧ ∀ᵐ x ∂μ, m x ≠ x := by
  refine theoremA_a hG hfin hc₀ (expands_of_gap (hG.isGraph hfin) hreg hc₀.le h1) ?_ hc h2
  simp only [hreg, lintegral_const, measure_univ, mul_one]
  exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)

end Paper10
