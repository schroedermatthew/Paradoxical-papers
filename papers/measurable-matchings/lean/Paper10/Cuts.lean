import Paper10.Rearrange
import Mathlib.Tactic.Linarith

/-!
# Paper 10: the edge measure (Sections 1.1, 2 and 6)

The edge measure is symmetric. If every edge between a set `Y` and its complement has an end in `W`, then `m(Y, X \ Y)` is at most the
integral of the degrees over `W`. With edge expansion this bounds the product `μ(Y) (1 - μ(Y))`.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} {G : SimpleGraph X} {A B W Y : Set X}

/-- The function `f = 1 + deg` of Section 6.2. -/
noncomputable def cost (G : SimpleGraph X) (x : X) : ℕ := 1 + deg G x

theorem one_le_cost (x : X) : 1 ≤ cost G x := Nat.le_add_right 1 _

section

variable [MeasurableEq X]

theorem measurable_deg_enn (hG : R.IsGraph G) : Measurable fun x => ((G.neighborSet x).encard : ℝ≥0∞) :=
  R.measurable_encard measurable_id hG.measurable fun _ _ h => hG.rel h

theorem encard_eq_deg (hG : R.IsGraph G) (x : X) : ((G.neighborSet x).encard : ℝ≥0∞) = deg G x := by
  rw [deg, ← (hG.finite x).cast_ncard_eq]; rfl

theorem measurable_deg (hG : R.IsGraph G) : Measurable (deg G) := by
  refine measurable_to_countable' fun n => ?_
  have h : deg G ⁻¹' {n} = {x | ((G.neighborSet x).encard : ℝ≥0∞) = n} := by
    ext x
    rw [mem_preimage, mem_singleton_iff, mem_ofPred_eq, encard_eq_deg hG, Nat.cast_inj]
  rw [h]
  exact (measurable_deg_enn hG).eq_const _ |>.setOf

theorem measurable_cost (hG : R.IsGraph G) : Measurable (cost G) := (measurable_deg hG).const_add 1

/-- The edge measure is symmetric. -/
theorem cut_symm (hG : R.IsGraph G) (hA : MeasurableSet A) (hB : MeasurableSet B) : cut μ G A B = cut μ G B A := by
  classical
  let f : X → X → ℝ≥0∞ := fun x y => if G.Adj x y ∧ x ∈ A ∧ y ∈ B then 1 else 0
  have hf : Measurable fun q : X × X => f q.1 q.2 := Measurable.ite
    (hG.measurable.and ((hA.mem.comp measurable_fst).and (hB.mem.comp measurable_snd))).setOf measurable_const measurable_const
  have h0 : ∀ x y, ¬R.r x y → f x y = 0 := fun x y h => ite_eq_right fun h' => h (hG.rel h'.1)
  have h1 : ∀ x, ∑' y, f x y = A.indicator (fun x => ((G.neighborSet x ∩ B).encard : ℝ≥0∞)) x := by
    intro x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, ← ENNReal.tsum_set_one, tsum_subtype (G.neighborSet x ∩ B) fun _ => (1 : ℝ≥0∞)]
      refine tsum_congr fun y => ?_
      simp only [f, indicator_apply, mem_inter_iff, SimpleGraph.mem_neighborSet, hx, true_and]
    · rw [indicator_of_notMem hx, tsum_eq_zero_iff]
      exact fun y => ite_eq_right fun h => hx h.2.1
  have h2 : ∀ y, ∑' x, f x y = B.indicator (fun y => ((G.neighborSet y ∩ A).encard : ℝ≥0∞)) y := by
    intro y
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy, ← ENNReal.tsum_set_one, tsum_subtype (G.neighborSet y ∩ A) fun _ => (1 : ℝ≥0∞)]
      refine tsum_congr fun x => ?_
      simp only [f, indicator_apply, mem_inter_iff, SimpleGraph.mem_neighborSet, hy, and_true, G.adj_comm y x]
    · rw [indicator_of_notMem hy, tsum_eq_zero_iff]
      exact fun x => ite_eq_right fun h => hy h.2.2
  have h3 := R.lemma1 f hf h0
  rw [lintegral_congr h1, lintegral_congr h2, lintegral_indicator hA, lintegral_indicator hB] at h3
  exact h3

theorem measurable_cut_fun (hG : R.IsGraph G) (hB : MeasurableSet B) :
    Measurable fun x => ((G.neighborSet x ∩ B).encard : ℝ≥0∞) :=
  R.measurable_encard (S := fun x y => y ∈ G.neighborSet x ∩ B) measurable_id (hG.measurable.and (hB.mem.comp measurable_snd))
    fun _ _ h => hG.rel h.1

/-- If every edge between `Y` and its complement has an end in `W`, then the edge measure of this cut is at most the integral of the
degrees over `W`. -/
theorem cut_le_of_cover (hG : R.IsGraph G) (hY : MeasurableSet Y) (hW : MeasurableSet W)
    (h : ∀ y ∈ Y, ∀ z ∉ Y, G.Adj y z → y ∈ W ∨ z ∈ W) : cut μ G Y Yᶜ ≤ ∫⁻ x in W, (deg G x : ℝ≥0∞) ∂μ := by
  have hdeg : ∀ x (B : Set X), ((G.neighborSet x ∩ B).encard : ℝ≥0∞) ≤ deg G x := fun x B => by
    rw [← encard_eq_deg hG]; exact ENat.toENNReal_le.2 (encard_le_encard inter_subset_left)
  -- the edges that start in `W`, and those that start outside `W` and therefore end in `W`
  have h1 : cut μ G Y Yᶜ ≤ ∫⁻ x in Y ∩ W, (deg G x : ℝ≥0∞) ∂μ + cut μ G (Y \ W) (W \ Y) := by
    rw [cut, ← lintegral_inter_add_sdiff _ Y hW, cut]
    refine add_le_add (lintegral_mono fun x => hdeg x _) (setLIntegral_mono' (hY.diff hW) fun x hx => ?_)
    refine ENat.toENNReal_le.2 (encard_le_encard fun z hz => ⟨hz.1, ?_⟩)
    exact ⟨(h x hx.1 z hz.2 hz.1).resolve_left hx.2, hz.2⟩
  refine h1.trans ?_
  rw [cut_symm hG (hY.diff hW) (hW.diff hY), cut]
  have h2 : ∫⁻ x in W, (deg G x : ℝ≥0∞) ∂μ = ∫⁻ x in W ∩ Y, (deg G x : ℝ≥0∞) ∂μ + ∫⁻ x in W \ Y, (deg G x : ℝ≥0∞) ∂μ :=
    (lintegral_inter_add_sdiff _ W hY).symm
  rw [h2, inter_comm]
  gcongr with x
  exact hdeg x _

/-- The combination of edge expansion, a cover of the boundary edges and the bound for integrals of degrees on small sets. -/
theorem expansion_bound [IsProbabilityMeasure μ] (hG : R.IsGraph G) (hint : ∫⁻ x, (cost G x : ℝ≥0∞) ∂μ ≠ ∞) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hexp : Expands μ G c₀) (hY : MeasurableSet Y) (hW : MeasurableSet W) (h : ∀ y ∈ Y, ∀ z ∉ Y, G.Adj y z → y ∈ W ∨ z ∈ W)
    {b : ℝ} {j : ℕ} (hb : 1 ≤ b) (hWm : μ.real W ≤ b * (2 ^ j)⁻¹) :
    c₀ * (μ.real Y * (1 - μ.real Y)) ≤ b * (2 ^ j)⁻¹ * avg μ (cost G) j := by
  have h1 : ENNReal.ofReal c₀ * μ Y * μ Yᶜ ≤ ENNReal.ofReal (b * (2 ^ j)⁻¹ * avg μ (cost G) j) := by
    refine (hexp Y hY).trans ((cut_le_of_cover hG hY hW h).trans (le_trans ?_ (setLIntegral_le (measurable_cost hG) hint hb hWm)))
    refine lintegral_mono fun x => ?_
    exact_mod_cast (Nat.le_add_left _ _ : deg G x ≤ cost G x)
  have h2 : ENNReal.ofReal c₀ * μ Y * μ Yᶜ = ENNReal.ofReal (c₀ * (μ.real Y * (1 - μ.real Y))) := by
    have h3 : 0 ≤ 1 - μ.real Y := by linarith [measureReal_le_one (μ := μ) (s := Y)]
    rw [ENNReal.ofReal_mul hc₀, ENNReal.ofReal_mul measureReal_nonneg, ← probReal_compl_eq_one_sub hY, measureReal_def, measureReal_def,
      ENNReal.ofReal_toReal (by finiteness), ENNReal.ofReal_toReal (by finiteness), mul_assoc]
  rw [h2] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (by linarith) (by positivity)) (avg_nonneg j))).1 h1

end

end Paper10
