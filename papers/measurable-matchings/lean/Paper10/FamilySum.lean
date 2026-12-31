import Paper10.Cuts
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Paper 10: sums over the members of a family

For a Borel family of pairwise disjoint finite sets the integral of a function over the union is the "sum over the members" of the sums
of its values. In particular the integral is at least `a |𝒦|_μ` if the sum over every member is at least `a`. We apply this to the edges
that leave the members (`edgesOut`).
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} [MeasurableEq X] {𝒦 : Set (Set X)}

namespace MPRel.IsFam

variable (h : R.IsFam 𝒦) {w : X → ℝ≥0∞}
include h

/-- Every member divides the sum of the values of `w` equally among its points. -/
theorem lintegral_mean (hw : Measurable w) : ∫⁻ x in ⋃₀ 𝒦, w x ∂μ =
    ∫⁻ x in ⋃₀ 𝒦, ({y | ∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K}.encard : ℝ≥0∞)⁻¹ * ∑' y : {y | ∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K}, w y ∂μ := by
  classical
  let S : X → X → Prop := fun x y => ∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K
  have hS : Measurable fun q : X × X => S q.1 q.2 := h.measurable
  let f : X → X → ℝ≥0∞ := fun x y => if S x y then ({z | S x z}.encard : ℝ≥0∞)⁻¹ * w y else 0
  have hf : Measurable fun q : X × X => f q.1 q.2 := Measurable.ite hS.setOf
    ((h.measurable_size.comp measurable_fst).inv.mul (hw.comp measurable_snd)) measurable_const
  have h0 : ∀ x y, ¬R.r x y → f x y = 0 := fun x y hxy => ite_eq_right fun ⟨K, hK, h1, h2⟩ => hxy (h.rel K hK x h1 y h2)
  have h1 : ∀ x, ∑' y, f x y = (⋃₀ 𝒦).indicator (fun x => ({y | S x y}.encard : ℝ≥0∞)⁻¹ * ∑' y : {y | S x y}, w y) x := by
    intro x
    have h2 : ∑' y, f x y = ({y | S x y}.encard : ℝ≥0∞)⁻¹ * ∑' y : {y | S x y}, w y := by
      rw [tsum_subtype {y | S x y} w, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun y => ?_
      simp only [f, indicator_apply, mem_ofPred_eq, mul_ite, mul_zero]
    rw [h2]
    by_cases hx : x ∈ ⋃₀ 𝒦
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, tsum_subtype {y | S x y} w]
      have h3 : {y | S x y} = ∅ := eq_empty_of_forall_notMem fun y ⟨K, hK, h4, _⟩ => hx ⟨K, hK, h4⟩
      rw [h3]; simp
  have h2 : ∀ y, ∑' x, f x y = (⋃₀ 𝒦).indicator w y := by
    intro y
    by_cases hy : y ∈ ⋃₀ 𝒦
    · rw [indicator_of_mem hy]
      obtain ⟨K, hK, hyK⟩ := hy
      have h3 : ∀ x, f x y = K.indicator (fun _ => (K.encard : ℝ≥0∞)⁻¹ * w y) x := by
        intro x
        by_cases hx : x ∈ K
        · rw [indicator_of_mem hx]
          simp only [f]
          rw [ite_eq_left (show S x y from ⟨K, hK, hx, hyK⟩), show {z | S x z} = K from h.setOf_eq hK hx]
        · rw [indicator_of_notMem hx]
          exact ite_eq_right fun ⟨L, hL, h4, h5⟩ => hx (h.eq_of_mem hL hK h5 hyK ▸ h4)
      rw [tsum_congr h3, ← tsum_subtype K fun _ => (K.encard : ℝ≥0∞)⁻¹ * w y, ENNReal.tsum_set_const, ← mul_assoc,
        ENNReal.mul_inv_cancel, one_mul]
      · exact_mod_cast (encard_pos.2 (h.nonempty K hK)).ne'
      · rw [← (h.finite K hK).cast_ncard_eq]; exact ENNReal.natCast_ne_top _
    · rw [indicator_of_notMem hy, tsum_eq_zero_iff]
      exact fun x => ite_eq_right fun ⟨K, hK, _, h4⟩ => hy ⟨K, hK, h4⟩
  have h3 := R.lemma1 f hf h0
  rw [lintegral_congr h1, lintegral_congr h2, lintegral_indicator h.measurableSet_sUnion, lintegral_indicator h.measurableSet_sUnion] at h3
  exact h3.symm

theorem mul_count_le_lintegral (hw : Measurable w) {a : ℝ≥0∞} (h1 : ∀ K ∈ 𝒦, a ≤ ∑' y : K, w y) : a * count μ 𝒦 ≤ ∫⁻ x in ⋃₀ 𝒦, w x ∂μ := by
  have h2 : Measurable fun x => ({y | ∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K}.encard : ℝ≥0∞)⁻¹ := h.measurable_size.inv
  rw [h.lintegral_mean hw, h.count_eq, ← lintegral_const_mul _ h2]
  refine setLIntegral_mono' h.measurableSet_sUnion fun x ⟨K, hK, hx⟩ => ?_
  rw [mul_comm]
  gcongr
  rw [h.setOf_eq hK hx]; exact h1 K hK

theorem lintegral_le_mul_count (hw : Measurable w) {a : ℝ≥0∞} (h1 : ∀ K ∈ 𝒦, ∑' y : K, w y ≤ a) : ∫⁻ x in ⋃₀ 𝒦, w x ∂μ ≤ a * count μ 𝒦 := by
  have h2 : Measurable fun x => ({y | ∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K}.encard : ℝ≥0∞)⁻¹ := h.measurable_size.inv
  rw [h.lintegral_mean hw, h.count_eq, ← lintegral_const_mul _ h2]
  refine setLIntegral_mono' h.measurableSet_sUnion fun x ⟨K, hK, hx⟩ => ?_
  rw [mul_comm]
  gcongr
  rw [h.setOf_eq hK hx]; exact h1 K hK

end MPRel.IsFam

/-- The edges from `K` to its complement. -/
def edgesOut (G : SimpleGraph X) (K : Set X) : Set (X × X) := {e | e.1 ∈ K ∧ e.2 ∉ K ∧ G.Adj e.1 e.2}

omit [MeasurableSpace X] [MeasurableEq X] in
/-- Counting these edges at their ends in `K`. -/
theorem tsum_edgesOut (G : SimpleGraph X) (K : Set X) :
    ∑' x : K, ((G.neighborSet (x : X) ∩ Kᶜ).encard : ℝ≥0∞) = ((edgesOut G K).encard : ℝ≥0∞) := by
  classical
  rw [← ENNReal.tsum_set_one, tsum_subtype (edgesOut G K) fun _ => (1 : ℝ≥0∞), _root_.tsum_prod',
    tsum_subtype K fun x => ((G.neighborSet x ∩ Kᶜ).encard : ℝ≥0∞)]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx, ← ENNReal.tsum_set_one, tsum_subtype (G.neighborSet x ∩ Kᶜ) fun _ => (1 : ℝ≥0∞)]
    refine tsum_congr fun y => ?_
    simp only [indicator_apply, edgesOut, mem_ofPred_eq, mem_inter_iff, SimpleGraph.mem_neighborSet, mem_compl_iff, hx, true_and, and_comm]
  · rw [indicator_of_notMem hx, eq_comm, tsum_eq_zero_iff]
    exact fun y => indicator_of_notMem (fun h : (x, y) ∈ edgesOut G K => hx h.1) _

omit [MeasurableSpace X] [MeasurableEq X] in
theorem finite_edgesOut {G : SimpleGraph X} (hfin : ∀ x, (G.neighborSet x).Finite) {K : Set X} (hK : K.Finite) : (edgesOut G K).Finite := by
  refine (hK.biUnion fun x _ => (finite_singleton x).prod (hfin x)).subset fun e he => ?_
  exact mem_biUnion he.1 ⟨rfl, he.2.2⟩

omit [MeasurableSpace X] [MeasurableEq X] in
/-- Counting the outgoing edges of a finite set at its points. -/
theorem sum_edgesOut {G : SimpleGraph X} (hfin : ∀ x, (G.neighborSet x).Finite) {K : Set X} (hK : K.Finite) :
    ∑ x ∈ hK.toFinset, (G.neighborSet x ∩ Kᶜ).ncard = (edgesOut G K).ncard := by
  have h1 := tsum_edgesOut G K
  rw [← (finite_edgesOut hfin hK).cast_ncard_eq, tsum_subtype K fun x => ((G.neighborSet x ∩ Kᶜ).encard : ENNReal),
    tsum_eq_sum (s := hK.toFinset) fun x hx => indicator_of_notMem (by simpa using hx) _] at h1
  have h2 : ∀ x ∈ hK.toFinset, K.indicator (fun x => ((G.neighborSet x ∩ Kᶜ).encard : ENNReal)) x =
      ((G.neighborSet x ∩ Kᶜ).ncard : ENNReal) := fun x hx => by
    rw [indicator_of_mem (by simpa using hx), ← ((hfin x).subset inter_subset_left).cast_ncard_eq]; rfl
  rw [Finset.sum_congr rfl h2, ← Nat.cast_sum] at h1
  exact Nat.cast_injective (R := ENNReal) h1

end Paper10
