import Paper10.Cuts
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Paper 10: the measure on the edges (Sections 9 and 10.3)

The edge measure lives on the pairs `(x, y)`. The integral of a function `g` is the integral over `X` of the sum of `g (x, y)` over the
neighbors `y` of `x`. By mass transport it does not change when the two ends are exchanged. For a regular graph of degree `d` both
projections of the edge measure to `X` are `d μ`. So a square-integrable function on `X` gives square-integrable functions of the two
ends.
-/

namespace Paper10

open MeasureTheory Set Function ProbabilityTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} [MeasurableEq X] {G : SimpleGraph X} {d : ℕ}

/-- The counting measures on the sets of neighbors. -/
noncomputable def nbKernel (hG : R.IsGraph G) : Kernel X X where
  toFun x := Measure.count.restrict (G.neighborSet x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have h : (fun x => (Measure.count.restrict (G.neighborSet x)) s) = fun x => ((G.neighborSet x ∩ s).encard : ℝ≥0∞) := funext fun x => by
      rw [Measure.restrict_apply hs, inter_comm, Measure.count_apply ((hG.finite x).measurableSet.inter hs)]
    rw [h]; exact measurable_cut_fun hG hs

/-- The edge measure on the pairs of neighbors. -/
noncomputable def edgeMeasure (hG : R.IsGraph G) : Measure (X × X) := μ ⊗ₘ nbKernel hG

theorem nbKernel_apply (hG : R.IsGraph G) (x : X) : nbKernel hG x = Measure.count.restrict (G.neighborSet x) := rfl

theorem lintegral_nb (hG : R.IsGraph G) (x : X) (f : X → ℝ≥0∞) : ∫⁻ y, f y ∂nbKernel hG x = ∑' y : G.neighborSet x, f y := by
  rw [nbKernel_apply, ← lintegral_indicator (hG.finite x).measurableSet, lintegral_count, tsum_subtype]

theorem integrable_nb (hG : R.IsGraph G) (x : X) (f : X → ℝ) : Integrable f (nbKernel hG x) := by
  rw [nbKernel_apply, ← (hG.finite x).coe_toFinset, ← Set.biUnion_of_singleton ((hG.finite x).toFinset : Set X)]
  exact integrableOn_finset_iUnion.2 fun y _ => integrableOn_singleton (by simp) (by simp)

theorem integral_nb (hG : R.IsGraph G) (x : X) (f : X → ℝ) : ∫ y, f y ∂nbKernel hG x = ∑' y : G.neighborSet x, f y := by
  have h := integrable_nb hG x f
  rw [nbKernel_apply, ← (hG.finite x).coe_toFinset] at h ⊢
  rw [setIntegral_finset _ h, Finset.tsum_subtype' _ f]
  exact Finset.sum_congr rfl fun y _ => by rw [measureReal_def, Measure.count_singleton]; simp

/-- In a graph of bounded degree the counting measures are uniformly bounded. -/
theorem isFiniteKernel_nb (hG : R.IsGraph G) (hdeg : ∀ x, deg G x ≤ d) : IsFiniteKernel (nbKernel hG) := by
  refine ⟨⟨d, ENNReal.natCast_lt_top d, fun x => ?_⟩⟩
  rw [nbKernel_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, Measure.count_apply (hG.finite x).measurableSet,
    encard_eq_deg hG]
  exact_mod_cast hdeg x

section Regular

variable [IsFiniteMeasure μ] (hG : R.IsGraph G) (hreg : ∀ x, deg G x = d)
include hreg

theorem lintegral_edge {g : X × X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ e, g e ∂edgeMeasure hG = ∫⁻ x, ∑' y : G.neighborSet x, g (x, y) ∂μ := by
  have := isFiniteKernel_nb hG fun x => (hreg x).le
  rw [edgeMeasure, Measure.lintegral_compProd hg]
  exact lintegral_congr fun x => lintegral_nb hG x fun y => g (x, y)

/-- **Mass transport for the edges.** The edge measure is symmetric. -/
theorem measurePreserving_swap : MeasurePreserving Prod.swap (edgeMeasure hG) (edgeMeasure hG) := by
  classical
  refine ⟨_root_.measurable_swap, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply _root_.measurable_swap hs, ← lintegral_indicator_one hs, ← lintegral_indicator_one (_root_.measurable_swap hs),
    lintegral_edge hG hreg (measurable_one.indicator hs), lintegral_edge hG hreg (measurable_one.indicator (_root_.measurable_swap hs))]
  let f : X → X → ℝ≥0∞ := fun x y => if G.Adj x y then s.indicator 1 (x, y) else 0
  have hf : Measurable fun q : X × X => f q.1 q.2 :=
    Measurable.ite hG.measurable.setOf (measurable_one.indicator hs) measurable_const
  have h1 := R.lemma1 f hf fun x y h => ite_eq_right fun e => h (hG.rel e)
  have h2 : ∀ x, ∑' y : G.neighborSet x, s.indicator (1 : X × X → ℝ≥0∞) (x, y) = ∑' y, f x y := fun x => by
    rw [tsum_subtype (G.neighborSet x) fun y => s.indicator (1 : X × X → ℝ≥0∞) (x, y)]
    exact tsum_congr fun y => by simp only [f, indicator_apply, SimpleGraph.mem_neighborSet]
  have h3 : ∀ x, ∑' y : G.neighborSet x, (Prod.swap ⁻¹' s).indicator (1 : X × X → ℝ≥0∞) (x, y) = ∑' y, f y x := fun x => by
    rw [tsum_subtype (G.neighborSet x) fun y => (Prod.swap ⁻¹' s).indicator (1 : X × X → ℝ≥0∞) (x, y)]
    exact tsum_congr fun y => by simp only [f, indicator_apply, SimpleGraph.mem_neighborSet, mem_preimage, Prod.swap_prod_mk, G.adj_comm x y]; rfl
  rw [lintegral_congr h2, lintegral_congr h3, h1]

/-- The projection of the edge measure to the first end. -/
theorem map_fst_edge : (edgeMeasure hG).map Prod.fst = (d : ℝ≥0∞) • μ := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply measurable_fst hs, ← lintegral_indicator_one (measurable_fst hs),
    lintegral_edge hG hreg (measurable_one.indicator (measurable_fst hs)), _root_.smul_apply, ← lintegral_indicator_one hs, smul_eq_mul,
    ← lintegral_const_mul _ (measurable_one.indicator hs)]
  refine lintegral_congr fun x => ?_
  change ∑' _ : G.neighborSet x, s.indicator (1 : X → ℝ≥0∞) x = _
  rw [ENNReal.tsum_set_const, encard_eq_deg hG, hreg]

theorem map_snd_edge : (edgeMeasure hG).map Prod.snd = (d : ℝ≥0∞) • μ := by
  have h : (Prod.snd : X × X → X) = Prod.fst ∘ Prod.swap := rfl
  rw [h, ← Measure.map_map measurable_fst _root_.measurable_swap, (measurePreserving_swap hG hreg).map_eq, map_fst_edge hG hreg]

/-- A square-integrable function of the first end is square-integrable for the edge measure. -/
theorem memLp_fst {f : X → ℝ} (hf : MemLp f 2 μ) : MemLp (fun e : X × X => f e.1) 2 (edgeMeasure hG) := by
  have h : MemLp f 2 ((edgeMeasure hG).map Prod.fst) := by
    rw [map_fst_edge hG hreg]; exact hf.smul_measure (ENNReal.natCast_ne_top d)
  exact h.comp_of_map measurable_fst.aemeasurable

theorem memLp_snd {f : X → ℝ} (hf : MemLp f 2 μ) : MemLp (fun e : X × X => f e.2) 2 (edgeMeasure hG) := by
  have h : MemLp f 2 ((edgeMeasure hG).map Prod.snd) := by
    rw [map_snd_edge hG hreg]; exact hf.smul_measure (ENNReal.natCast_ne_top d)
  exact h.comp_of_map measurable_snd.aemeasurable

/-- The integral over the edges of a square-integrable function. -/
theorem integral_edge {g : X × X → ℝ} (hg : Integrable g (edgeMeasure hG)) :
    ∫ e, g e ∂edgeMeasure hG = ∫ x, ∑' y : G.neighborSet x, g (x, y) ∂μ := by
  have := isFiniteKernel_nb hG fun x => (hreg x).le
  rw [edgeMeasure] at hg ⊢
  rw [Measure.integral_compProd hg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => integral_nb hG x fun y => g (x, y))

theorem integral_sq_fst {f : X → ℝ} (hf : MemLp f 2 μ) : ∫ e, f e.1 ^ 2 ∂edgeMeasure hG = d * ∫ x, f x ^ 2 ∂μ := by
  have h := integral_map (μ := edgeMeasure hG) measurable_fst.aemeasurable (f := fun x => f x ^ 2)
    (by rw [map_fst_edge hG hreg]; exact (hf.aestronglyMeasurable.pow 2).smul_measure _)
  rw [← h, map_fst_edge hG hreg, integral_smul_measure]; simp

theorem integral_swap {g : X × X → ℝ} : ∫ e, g e.swap ∂edgeMeasure hG = ∫ e, g e ∂edgeMeasure hG :=
  (measurePreserving_swap hG hreg).integral_comp' (f := MeasurableEquiv.prodComm) g

theorem integral_sq_snd {f : X → ℝ} (hf : MemLp f 2 μ) : ∫ e, f e.2 ^ 2 ∂edgeMeasure hG = d * ∫ x, f x ^ 2 ∂μ := by
  rw [← integral_sq_fst hG hreg hf]; exact integral_swap hG hreg (g := fun e => f e.1 ^ 2)

end Regular

end Paper10
