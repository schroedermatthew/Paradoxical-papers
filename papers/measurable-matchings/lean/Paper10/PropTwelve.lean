import Paper10.Rotation
import Paper10.SelectedEdges
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Paper 10: a spectral consequence of the strict Tutte condition (Proposition 12)

`adjointOp` is the operator `B*` as a bounded operator from `L²(X, μ)` to the square-integrable functions on the edges. Under (2) its range is
closed by the bound for the signless Laplacian, and the indicator function of a sparse matching does not belong to it. The orthogonal
projection gives a nonzero symmetric edge function whose sum is zero at almost every vertex.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} [MeasurableEq X] {G : SimpleGraph X} {d : ℕ}

/-- The square of the norm of a class of square-integrable functions. -/
theorem norm_sq_toLp {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {f : Y → ℝ} (hf : MemLp f 2 ν) : ‖hf.toLp f‖ ^ 2 = ∫ y, f y ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with y hy
  rw [hy, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem norm_sq_Lp {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} (f : Lp ℝ 2 ν) : ‖f‖ ^ 2 = ∫ y, f y ^ 2 ∂ν := by
  rw [← norm_sq_toLp (Lp.memLp f), Lp.toLp_coeFn]

section Operator

variable [IsFiniteMeasure μ] (hG : R.IsGraph G) (hreg : ∀ x, deg G x = d)

include hreg in
theorem integral_endSum_le {f : X → ℝ} (hf : MemLp f 2 μ) : ∫ e, endSum f e ^ 2 ∂edgeMeasure hG ≤ 4 * d * ∫ x, f x ^ 2 ∂μ := by
  have h1 := (memLp_fst hG hreg hf).integrable_sq
  have h2 := (memLp_snd hG hreg hf).integrable_sq
  have h3 : ∫ e, endSum f e ^ 2 ∂edgeMeasure hG ≤ ∫ e, (2 * f e.1 ^ 2 + 2 * f e.2 ^ 2) ∂edgeMeasure hG := by
    refine integral_mono (memLp_endSum hG hreg hf).integrable_sq ((h1.const_mul 2).add (h2.const_mul 2)) fun e => ?_
    simp only [endSum]
    nlinarith [sq_nonneg (f e.1 - f e.2)]
  rw [integral_add (h1.const_mul 2) (h2.const_mul 2), integral_const_mul, integral_const_mul, integral_sq_fst hG hreg hf,
    integral_sq_snd hG hreg hf] at h3
  linarith

/-- The operator `B*` with `(B* p)(x, y) = p x + p y`. -/
noncomputable def adjointOp : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (edgeMeasure hG) :=
  LinearMap.mkContinuous
    { toFun := fun p => (memLp_endSum hG hreg (Lp.memLp p)).toLp _
      map_add' := fun p q => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ((endSum_congr hG hreg (Lp.coeFn_add p q)).trans (Filter.Eventually.of_forall fun e => ?_))
        simp only [endSum, Pi.add_apply]; ring
      map_smul' := fun a p => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ((endSum_congr hG hreg (Lp.coeFn_smul a p)).trans (Filter.Eventually.of_forall fun e => ?_))
        simp only [endSum, Pi.smul_apply, smul_eq_mul]; ring }
    (√(4 * d)) fun p => by
      refine Real.le_sqrt_of_sq_le ?_ |>.trans (le_of_eq ?_) (b := √(4 * d * ‖p‖ ^ 2))
      · change ‖(memLp_endSum hG hreg (Lp.memLp p)).toLp _‖ ^ 2 ≤ _
        rw [norm_sq_toLp, norm_sq_Lp]; exact integral_endSum_le hG hreg (Lp.memLp p)
      · rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg p)]

theorem adjointOp_apply (p : Lp ℝ 2 μ) : adjointOp hG hreg p =ᵐ[edgeMeasure hG] endSum p :=
  (memLp_endSum hG hreg (Lp.memLp p)).coeFn_toLp

/-- Values of the operator are symmetric. -/
theorem adjointOp_symm (p : Lp ℝ 2 μ) : ∀ᵐ e ∂edgeMeasure hG, adjointOp hG hreg p e.swap = adjointOp hG hreg p e := by
  have h1 := adjointOp_apply hG hreg p
  filter_upwards [h1, (measurePreserving_swap hG hreg).quasiMeasurePreserving.ae h1] with e h2 h3
  rw [h2, h3]; exact add_comm _ _

/-- **Closed range.** An inequality `γ ‖p‖² ≤ ‖B* p‖_E²` implies that the range is closed. -/
theorem isClosed_range_adjointOp {γ : ℝ} (hγ : 0 < γ)
    (hbound : ∀ p : X → ℝ, MemLp p 2 μ → γ * ∫ x, p x ^ 2 ∂μ ≤ (∫ e, endSum p e ^ 2 ∂edgeMeasure hG) / 2) :
    IsClosed (range (adjointOp hG hreg)) := by
  have h1 : ∀ p : Lp ℝ 2 μ, ‖p‖ ≤ (⟨√(1 / (2 * γ)), Real.sqrt_nonneg _⟩ : NNReal) * ‖adjointOp hG hreg p‖ := fun p => by
    have h2 : 2 * γ * ‖p‖ ^ 2 ≤ ‖adjointOp hG hreg p‖ ^ 2 := by
      have h3 := hbound p (Lp.memLp p)
      change 2 * γ * ‖p‖ ^ 2 ≤ ‖(memLp_endSum hG hreg (Lp.memLp p)).toLp _‖ ^ 2
      rw [norm_sq_toLp, norm_sq_Lp]; linarith
    have h4 : ‖p‖ ^ 2 ≤ (√(1 / (2 * γ)) * ‖adjointOp hG hreg p‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      linarith
    exact le_of_sq_le_sq h4 (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  exact (ContinuousLinearMap.antilipschitz_of_bound _ h1).isClosed_range (adjointOp hG hreg).uniformContinuous

/-- The orthogonal projection. A symmetric edge function that is not in the closed range of `B*` gives a nonzero symmetric edge function `g`
with `B g = 0`. -/
theorem exists_zero_sum (hcl : IsClosed (range (adjointOp hG hreg))) {f : Lp ℝ 2 (edgeMeasure hG)}
    (hsymm : ∀ᵐ e ∂edgeMeasure hG, f e.swap = f e) (hf : f ∉ range (adjointOp hG hreg)) :
    ∃ g : X × X → ℝ, Measurable g ∧ (∀ x y, g (x, y) = g (y, x)) ∧ MemLp g 2 (edgeMeasure hG) ∧ ∫ e, g e ^ 2 ∂edgeMeasure hG ≠ 0 ∧
      ∀ᵐ x ∂μ, sumAt G g x = 0 := by
  let K : Submodule ℝ (Lp ℝ 2 (edgeMeasure hG)) := (adjointOp hG hreg).range
  have hK : (K : Set (Lp ℝ 2 (edgeMeasure hG))) = range (adjointOp hG hreg) := Set.ext fun _ => LinearMap.mem_range
  have hKc : IsComplete (K : Set (Lp ℝ 2 (edgeMeasure hG))) := by rw [hK]; exact hcl.isComplete
  have : CompleteSpace K := completeSpace_coe_iff_isComplete.2 hKc
  set u := f - K.starProjection f with hu
  have hu0 : u ≠ 0 := by
    intro h
    have h1 : f = K.starProjection f := sub_eq_zero.1 h
    refine hf ?_
    rw [← hK, h1]; exact K.starProjection_apply_mem f
  have hperp : ∀ p : Lp ℝ 2 μ, Inner.inner ℝ u (adjointOp hG hreg p) = 0 := fun p => by
    refine (Submodule.mem_orthogonal' K u).1 (K.sub_starProjection_mem_orthogonal f) _ ?_
    change adjointOp hG hreg p ∈ (K : Set (Lp ℝ 2 (edgeMeasure hG)))
    rw [hK]; exact mem_range_self p
  -- the projection is symmetric
  have husymm : ∀ᵐ e ∂edgeMeasure hG, u e.swap = u e := by
    obtain ⟨p, hp⟩ : K.starProjection f ∈ range (adjointOp hG hreg) := by rw [← hK]; exact K.starProjection_apply_mem f
    have h1 := adjointOp_symm hG hreg p
    rw [hp] at h1
    have h2 := Lp.coeFn_sub f (K.starProjection f)
    filter_upwards [hsymm, h1, h2, (measurePreserving_swap hG hreg).quasiMeasurePreserving.ae h2] with e h3 h4 h5 h6
    rw [hu, h5, h6, Pi.sub_apply, Pi.sub_apply, h3, h4]
  -- a representative that is symmetric everywhere
  obtain ⟨v, hv, huv⟩ := (Lp.memLp u).aestronglyMeasurable
  let g : X × X → ℝ := fun e => (v e + v e.swap) / 2
  have hvm := hv.measurable
  have hgm : Measurable g := (hvm.add (hvm.comp _root_.measurable_swap)).div_const 2
  have hgu : u =ᵐ[edgeMeasure hG] g := by
    filter_upwards [husymm, huv, (measurePreserving_swap hG hreg).quasiMeasurePreserving.ae huv] with e h3 h4 h5
    simp only [g]
    rw [← h4, ← h5, h3]; ring
  have hgL : MemLp g 2 (edgeMeasure hG) := (Lp.memLp u).ae_eq hgu
  have hgs : ∀ x y, g (x, y) = g (y, x) := fun x y => by simp only [g, Prod.swap_prod_mk]; ring
  refine ⟨g, hgm, hgs, hgL, ?_, ?_⟩
  · have h1 : ∫ e, g e ^ 2 ∂edgeMeasure hG = ‖u‖ ^ 2 := by
      rw [norm_sq_Lp]; exact integral_congr_ae (by filter_upwards [hgu] with e he; rw [he])
    rw [h1]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hu0)
  · -- the sum `B g` is orthogonal to all square-integrable functions, in particular to itself
    have := isFiniteKernel_nb hG fun x => (hreg x).le
    have hBm : Measurable (sumAt G g) := by
      have h1 : sumAt G g = fun x => ∫ y, g (x, y) ∂nbKernel hG x := funext fun x => (integral_nb hG x fun y => g (x, y)).symm
      rw [h1]
      exact (hgm.stronglyMeasurable.integral_kernel_prod_right' (κ := nbKernel hG)).measurable
    have hB2 : ∀ x, sumAt G g x ^ 2 ≤ d * ∑' y : G.neighborSet x, g (x, y) ^ 2 := fun x => by
      have := (hG.finite x).to_subtype
      have := Fintype.ofFinite (G.neighborSet x)
      have hcard : ((Finset.univ : Finset (G.neighborSet x)).card : ℝ) = d := by
        rw [Finset.card_univ, ← Set.toFinset_card, ← ncard_eq_toFinset_card']; exact_mod_cast hreg x
      rw [sumAt, tsum_fintype, tsum_fintype, ← hcard]
      exact sq_sum_le_card_mul_sum_sq
    have hBi : Integrable (fun x => ∑' y : G.neighborSet x, g (x, y) ^ 2) μ := by
      have h1 : (fun x => ∑' y : G.neighborSet x, g (x, y) ^ 2) = fun x => ∫ y, g (x, y) ^ 2 ∂nbKernel hG x :=
        funext fun x => (integral_nb hG x fun y => g (x, y) ^ 2).symm
      rw [h1]
      have h2 : Integrable (fun e => g e ^ 2) (Measure.compProd μ (nbKernel hG)) := hgL.integrable_sq
      have h3 := ((Measure.integrable_compProd_iff h2.aestronglyMeasurable).1 h2).2
      have h4 : ∀ e, ‖g e ^ 2‖ = g e ^ 2 := fun e => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simpa only [h4] using h3
    have hBL : MemLp (sumAt G g) 2 μ := by
      rw [memLp_two_iff_integrable_sq hBm.aestronglyMeasurable]
      refine (hBi.const_mul d).mono' (hBm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hB2 x
    have h1 := adjoint hG hreg hgL (Filter.Eventually.of_forall fun e => hgs e.2 e.1) hBL
    have h2 : ∫ e, g e * endSum (sumAt G g) e ∂edgeMeasure hG = 0 := by
      have h3 := hperp (hBL.toLp _)
      rw [L2.inner_def] at h3
      rw [← h3]
      refine integral_congr_ae ?_
      filter_upwards [hgu, adjointOp_apply hG hreg (hBL.toLp _), endSum_congr hG hreg hBL.coeFn_toLp] with e h4 h5 h6
      rw [h5, h6, ← h4]; exact mul_comm _ _
    rw [h2, zero_div] at h1
    have h3 : ∀ x, sumAt G g x * sumAt G g x = sumAt G g x ^ 2 := fun x => (sq _).symm
    rw [integral_congr_ae (Filter.Eventually.of_forall h3), eq_comm, integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hBL.integrable_sq] at h1
    filter_upwards [h1] with x hx
    exact pow_eq_zero_iff two_ne_zero |>.1 hx

end Operator

/-- **Proposition 12.** Let `G` be regular of degree `d ≥ 2`.

* If `μ(I) ≤ c μ(N(I))` for all Borel independent sets `I`, with `0 ≤ c < 1`, then `⟨Q f, f⟩ ≥ (1 - c)² / (2 d) ‖f‖²` for all
  square-integrable `f`, where `Q = 2 d I - Δ` is the signless Laplacian.
* Under (2), with a constant `c < 1`, the range of `B*` is closed, and it is a proper subspace of the space of symmetric edge functions.
  There is a nonzero square-integrable symmetric edge function whose sum is zero at almost every vertex. -/
theorem proposition12 [StandardBorelSpace X] [IsProbabilityMeasure μ] {h : ℕ → PartialEquiv X X} (hG : IsGivenBy G μ h)
    (hfin : ∀ x, (G.neighborSet x).Finite) (hd : 2 ≤ d) (hreg : ∀ x, deg G x = d) :
    (∀ c : ℝ, 0 ≤ c → c < 1 → IndependentExpansion μ G c → ∀ f : X → ℝ, MemLp f 2 μ →
      (1 - c) ^ 2 / (2 * d) * ∫ x, f x ^ 2 ∂μ ≤ ∫ x, signless G f x * f x ∂μ) ∧
    ∀ c : ℝ, c < 1 → StrictTutte μ G c →
      IsClosed (range (adjointOp (hG.isGraph hfin) hreg)) ∧
      (∃ g : Lp ℝ 2 (edgeMeasure (hG.isGraph hfin)), (∀ᵐ e ∂edgeMeasure (hG.isGraph hfin), g e.swap = g e) ∧
        g ∉ range (adjointOp (hG.isGraph hfin) hreg)) ∧
      ∃ g : X × X → ℝ, Measurable g ∧ (∀ x y, g (x, y) = g (y, x)) ∧
        ∫⁻ x, ∑' y : G.neighborSet x, ENNReal.ofReal (g (x, y) ^ 2) ∂μ ≠ ∞ ∧
        ∫⁻ x, ∑' y : G.neighborSet x, ENNReal.ofReal (g (x, y) ^ 2) ∂μ ≠ 0 ∧ ∀ᵐ x ∂μ, sumAt G g x = 0 := by
  have hG' := hG.isGraph hfin
  have hbound : ∀ c : ℝ, 0 ≤ c → c < 1 → IndependentExpansion μ G c → ∀ f : X → ℝ, MemLp f 2 μ →
      (1 - c) ^ 2 / (2 * d) * ∫ x, f x ^ 2 ∂μ ≤ ∫ x, signless G f x * f x ∂μ :=
    fun c hc hc1 hI f hf => signless_bound hG' hreg (by omega) hc hc1 hI hf
  refine ⟨hbound, fun c hc h2 => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_measurableEmbedding_real X
  -- the constant may be taken nonnegative
  set c' := max c 0 with hc'
  have hc1 : c' < 1 := max_lt hc one_pos
  have hc0 : 0 ≤ c' := le_max_right _ _
  have h2' : StrictTutte μ G c' := fun A hA => (h2 A hA).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) measureReal_nonneg)
  have hI : IndependentExpansion μ G c' := fun I hI h => measure_independent_le hG' h2' hI h
  set γ := (1 - c') ^ 2 / (2 * d) with hγ
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hγ0 : 0 < γ := div_pos (pow_pos (by linarith) 2) (by positivity)
  have hb : ∀ p : X → ℝ, MemLp p 2 μ → γ * ∫ x, p x ^ 2 ∂μ ≤ (∫ e, endSum p e ^ 2 ∂edgeMeasure hG') / 2 := fun p hp => by
    rw [← signless_inner hG' hreg hp]; exact hbound c' hc0 hc1 hI p hp
  have hcl := isClosed_range_adjointOp hG' hreg hγ0 hb
  -- the sparse matching
  obtain ⟨r, hr⟩ := exists_nat_gt (4 / γ)
  obtain ⟨I, hIm, hsparse, hpos⟩ := exists_sparse hG' hφ.injective hφ.measurable (2 * r + 3)
  have hne : ∀ x, (G.neighborSet x).Nonempty := fun x => (ncard_pos (hfin x)).1 (by have := hreg x; rw [deg] at this; omega)
  obtain ⟨w, hwm, hw⟩ := exists_neighbor hG' hφ.injective hφ.measurable hne
  have := isFiniteKernel_nb hG' fun x => (hreg x).le
  have hν : IsFiniteMeasure (edgeMeasure hG') := by rw [edgeMeasure]; infer_instance
  have hsL : MemLp (selInd I w) 2 (edgeMeasure hG') := by
    classical
    refine MemLp.of_bound (measurable_selInd hIm hwm).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun e => ?_)
    rw [selInd]; split_ifs <;> norm_num
  have hsymm : ∀ᵐ e ∂edgeMeasure hG', hsL.toLp _ e.swap = hsL.toLp _ e := by
    filter_upwards [hsL.coeFn_toLp, (measurePreserving_swap hG' hreg).quasiMeasurePreserving.ae hsL.coeFn_toLp] with e h3 h4
    rw [h3, h4, selInd_swap]
  have hnot : hsL.toLp _ ∉ range (adjointOp hG' hreg) := by
    rintro ⟨p, hp⟩
    refine selected_ne_endSum hG' hreg hd (ae_infinite hG' hφ.injective hφ.measurable hc h2) hγ0 hb hr hIm hsparse hpos hwm hw (Lp.memLp p) ?_
    have h3 := adjointOp_apply hG' hreg p
    rw [hp] at h3
    exact hsL.coeFn_toLp.symm.trans h3
  refine ⟨hcl, ⟨_, hsymm, hnot⟩, ?_⟩
  obtain ⟨g, hg, hgs, hgL, hg0, hgB⟩ := exists_zero_sum hG' hreg hcl hsymm hnot
  have h3 : ∫⁻ x, ∑' y : G.neighborSet x, ENNReal.ofReal (g (x, y) ^ 2) ∂μ = ENNReal.ofReal (∫ e, g e ^ 2 ∂edgeMeasure hG') := by
    rw [ofReal_integral_eq_lintegral_ofReal hgL.integrable_sq (Filter.Eventually.of_forall fun e => sq_nonneg _),
      lintegral_edge hG' hreg (hg.pow_const 2).ennreal_ofReal]
  refine ⟨g, hg, hgs, by rw [h3]; exact ENNReal.ofReal_ne_top, ?_, hgB⟩
  rw [h3, Ne, ENNReal.ofReal_eq_zero, not_le]
  exact lt_of_le_of_ne (integral_nonneg fun e => sq_nonneg _) hg0.symm

end Paper10
