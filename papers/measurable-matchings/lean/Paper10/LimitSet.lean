import Paper10.Compare
import Paper10.Miss
import Paper10.Subsequence
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Paper 10: the limit set (proof of Proposition 10)

Whether a point `x` lies in a member of `critComps G L A`, and in which one, depends only on the part of `A` in the ball of radius `L`
about `x` (`critComps_congr`). So the members for a sequence of sets that converges at almost every point converge as well.
-/

namespace Paper10

open MeasureTheory Set Function Filter
open scoped ENNReal Topology

variable {X : Type*} {G : SimpleGraph X} {A A' K : Set X} {L : ℕ} {x : X}

/-- **Local determination.** If `A` and `A'` contain the same points of the ball of radius `L` about `x`, then a member for `A` that
contains `x` is also a member for `A'`. -/
theorem critComps_congr (h : ∀ y ∈ ball G L x, y ∈ A ↔ y ∈ A') (hK : K ∈ critComps G L A) (hx : x ∈ K) : K ∈ critComps G L A' := by
  obtain ⟨hxA, hKx⟩ := mem_oddComps_iff hK.1.1 hx
  obtain ⟨-, -, -, hfin, hodd⟩ := hK.1.1
  have hL : 0 < L := ((ncard_pos hfin).2 ⟨x, hx⟩).trans_le hK.1.2
  have hcl := oddComps_closed hK.1.1
  have h1 : K ⊆ ball G (L - 1) x := by
    have h2 := comp_subset_ball (G := G) (A := A) (x := x) (n := L - 1) (hKx ▸ hfin) hxA (by
      rw [← hKx]; exact hK.1.2.trans (by omega))
    rwa [← hKx] at h2
  have h2 : ∀ y ∈ K, y ∉ A' := fun y hy h3 =>
    (mem_oddComps_iff hK.1.1 hy).1 ((h y (ball_mono (Nat.sub_le L 1) (h1 hy))).2 h3)
  have h3 : K = comp G A' x := by
    refine Subset.antisymm ?_ ?_
    · have h4 : comp G A x ⊆ comp G A' x := by
        refine (comp_subset_of_closed (K := K ∩ comp G A' x) ⟨hx, mem_comp_self⟩ fun u hu v e hv => ?_).trans inter_subset_right
        have hvK := hcl u hu.1 v e hv
        exact ⟨hvK, (adj_comp (h2 x hx) hu.2 e).resolve_left (h2 v hvK)⟩
      conv_lhs => rw [hKx]
      exact h4
    · refine comp_subset_of_closed hx fun y hy z e hz => hcl y hy z e fun h4 => hz ((h z ?_).1 h4)
      have h5 := ball_trans (h1 hy) (mem_ball_one e)
      rwa [Nat.sub_add_cancel hL] at h5
  exact ⟨⟨⟨x, h2 x hx, h3, hfin, hodd⟩, hK.1.2⟩, hK.2⟩

variable [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} [MeasurableEq X] {φ : X → ℝ} [IsProbabilityMeasure μ]

/-- **Convergence of the members.** Let `B 0, B 1, …` converge to `A` at almost every point. Then `ρ` and the number of members
converge as well. -/
theorem tendsto_members (hG : R.IsGraph G) (hφ : Injective φ) (hφm : Measurable φ) {B : ℕ → Set X} (hB : ∀ k, MeasurableSet (B k))
    (hA : MeasurableSet A) (hconv : ∀ᵐ x ∂μ, ∀ᶠ k in atTop, x ∈ B k ↔ x ∈ A) :
    Tendsto (fun k => μ.real (B k)) atTop (𝓝 (μ.real A)) ∧ Tendsto (fun k => rest μ G L (B k)) atTop (𝓝 (rest μ G L A)) ∧
      Tendsto (fun k => (count μ (critComps G L (B k))).toReal) atTop (𝓝 (count μ (critComps G L A)).toReal) := by
  have hCB : ∀ k, R.IsFam (critComps G L (B k)) := fun k => isFam_critComps hG hφ hφm (hB k)
  have hCA : R.IsFam (critComps G L A) := isFam_critComps hG hφ hφm hA
  -- for almost every `x` the sets agree on the ball about `x` for large `k`
  have hball : ∀ᵐ x ∂μ, ∀ᶠ k in atTop, ∀ y ∈ ball G L x, y ∈ B k ↔ y ∈ A := by
    filter_upwards [R.ae_class hconv] with x hx
    exact ((finite_ball hG.finite).eventually_all).2 fun y hy => hx y (rel_of_mem_ball hG hy)
  have hmem : ∀ᵐ x ∂μ, ∀ᶠ k in atTop, ∀ K, x ∈ K → (K ∈ critComps G L (B k) ↔ K ∈ critComps G L A) := by
    filter_upwards [hball] with x hx
    filter_upwards [hx] with k hk K hxK
    exact ⟨fun h => critComps_congr hk h hxK, fun h => critComps_congr (fun y hy => (hk y hy).symm) h hxK⟩
  refine ⟨?_, ?_, ?_⟩
  · exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hA hB hconv)
  · refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
      (hA.union hCA.measurableSet_sUnion).compl (fun k => ((hB k).union (hCB k).measurableSet_sUnion).compl) ?_)
    filter_upwards [hconv, hmem] with x h1 h2
    filter_upwards [h1, h2] with k h3 h4
    refine not_congr (or_congr h3 ?_)
    exact ⟨fun ⟨K, hK, hx⟩ => ⟨K, (h4 K hx).1 hK, hx⟩, fun ⟨K, hK, hx⟩ => ⟨K, (h4 K hx).2 hK, hx⟩⟩
  · have h0 : ∀ {B : Set X}, R.IsFam (critComps G L B) → count μ (critComps G L B) = ∫⁻ x, (⋃₀ critComps G L B).indicator
        (fun x => ({y | ∃ K ∈ critComps G L B, x ∈ K ∧ y ∈ K}.encard : ℝ≥0∞)⁻¹) x ∂μ := fun h => by
      rw [h.count_eq, lintegral_indicator h.measurableSet_sUnion]
    have h1 := tendsto_lintegral_of_dominated_convergence (μ := μ) (fun _ => (1 : ℝ≥0∞))
      (F := fun k => (⋃₀ critComps G L (B k)).indicator fun x => ({y | ∃ K ∈ critComps G L (B k), x ∈ K ∧ y ∈ K}.encard : ℝ≥0∞)⁻¹)
      (f := (⋃₀ critComps G L A).indicator fun x => ({y | ∃ K ∈ critComps G L A, x ∈ K ∧ y ∈ K}.encard : ℝ≥0∞)⁻¹)
      (fun k => (hCB k).measurable_size.inv.indicator (hCB k).measurableSet_sUnion) (fun k => Eventually.of_forall fun x => ?_)
      (by simp) ?_
    · rw [h0 hCA]
      have h2 : ∫⁻ x, (⋃₀ critComps G L A).indicator (fun x => ({y | ∃ K ∈ critComps G L A, x ∈ K ∧ y ∈ K}.encard : ℝ≥0∞)⁻¹) x ∂μ ≠ ∞ := by
        rw [← h0 hCA]; exact ne_top_of_le_ne_top (measure_ne_top _ _) hCA.count_le_sUnion
      refine ((ENNReal.tendsto_toReal h2).comp h1).congr fun k => ?_
      rw [h0 (hCB k)]; rfl
    · by_cases hx : x ∈ ⋃₀ critComps G L (B k)
      · rw [indicator_of_mem hx]
        obtain ⟨K, hK, hxK⟩ := hx
        rw [(hCB k).setOf_eq hK hxK, ENNReal.inv_le_one]
        have h3 : (1 : ℕ∞) ≤ K.encard := one_le_encard_iff_nonempty.2 ⟨x, hxK⟩
        exact_mod_cast ENat.toENNReal_le.2 h3
      · rw [indicator_of_notMem hx]; exact zero_le
    · filter_upwards [hmem] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hx] with k hk
      by_cases h3 : x ∈ ⋃₀ critComps G L A
      · obtain ⟨K, hK, hxK⟩ := h3
        have hK' := (hk K hxK).2 hK
        rw [indicator_of_mem (show x ∈ ⋃₀ critComps G L A from ⟨K, hK, hxK⟩),
          indicator_of_mem (show x ∈ ⋃₀ critComps G L (B k) from ⟨K, hK', hxK⟩), hCA.setOf_eq hK hxK, (hCB k).setOf_eq hK' hxK]
      · have h4 : x ∉ ⋃₀ critComps G L (B k) := by
          rintro ⟨K, hK, hxK⟩; exact h3 ⟨K, (hk K hxK).1 hK, hxK⟩
        rw [indicator_of_notMem h3, indicator_of_notMem h4]

end Paper10
