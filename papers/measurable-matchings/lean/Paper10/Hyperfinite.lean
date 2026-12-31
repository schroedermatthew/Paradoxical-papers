import Paper10.Markers
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Paper 10: the powers of one transformation give a hyperfinite relation (Section 10.2)

`Hyperfinite μ r` is the definition of Section 10.2. The first power of `T` already connects each orbit, so the connectedness relation of the
graph in Proposition 3 is the orbit relation of `T` (`powerGraph_reachable`). The paper quotes the theorem of Weiss and Slaman–Steel for its
hyperfiniteness. For the definition with null sets there is a short direct proof (`hyperfinite_orbits`): take markers `S k` whose measures are
at most `2⁻ᵏ`, let `C n` be the union of the sets `S k` with `k ≥ n`, and call two points of an orbit `n`-equivalent if no point of `C n`
separates them.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- After discarding an invariant null set, `r` is an increasing union of Borel equivalence relations with finite classes. -/
def Hyperfinite (μ : Measure X) (r : X → X → Prop) : Prop :=
  ∃ Z, MeasurableSet Z ∧ μ Z = 0 ∧ (∀ x y, r x y → (x ∈ Z ↔ y ∈ Z)) ∧ ∃ E : ℕ → X → X → Prop,
    (∀ n, Equivalence (E n)) ∧ (∀ n, Measurable fun q : X × X => E n q.1 q.2) ∧ (∀ n x, {y | E n x y}.Finite) ∧
      (∀ n x y, E n x y → E (n + 1) x y) ∧ ∀ x ∉ Z, ∀ y, r x y ↔ ∃ n, E n x y

variable {T : X ≃ᵐ X} {S : Set X} {N : ℕ}

/-- Markers at distances at least `N` have measure at most `1 / N`. -/
theorem IsMarker.mul_measure_le (hS : IsMarker T N S) (hT : MeasurePreserving T μ μ) : N * μ S ≤ μ univ := by
  have h1 : ∀ j : ℕ, MeasurableSet (power T j ⁻¹' S) := fun j => (power T j).measurable hS.measurable
  have h2 : μ (⋃ j ∈ Finset.range N, power T j ⁻¹' S) = ∑ j ∈ Finset.range N, μ (power T j ⁻¹' S) := by
    refine measure_biUnion_finset (fun i hi j hj hij => Set.disjoint_left.2 fun x hx hy => ?_) fun j _ => h1 j
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    have h3 := hS.far _ hx (j - i) (by rw [← power_add, sub_add_cancel]; exact hy) (by omega)
    rw [le_abs] at h3; omega
  have h3 : ∀ j ∈ Finset.range N, μ (power T j ⁻¹' S) = μ S := fun j _ =>
    (measurePreserving_power hT j).measure_preimage hS.measurable.nullMeasurableSet
  rw [Finset.sum_congr rfl h3, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  rw [← h2]; exact measure_mono (subset_univ _)

/-- Two points of an orbit are not separated by `C`: the half-open interval between them does not meet `C`. -/
def Near (T : X ≃ᵐ X) (C : Set X) (x y : X) : Prop := ∃ k : ℤ, power T k x = y ∧ ∀ i : ℤ, min 0 k < i → i ≤ max 0 k → power T i x ∉ C

theorem near_equivalence (T : X ≃ᵐ X) (C : Set X) : Equivalence (Near T C) where
  refl _ := ⟨0, power_zero, fun i h1 h2 => by omega⟩
  symm := by
    rintro x _ ⟨k, rfl, h⟩
    refine ⟨-k, power_neg_power k x, fun i h1 h2 => ?_⟩
    rw [← power_add]; exact h _ (by omega) (by omega)
  trans := by
    rintro x _ _ ⟨k, rfl, h⟩ ⟨l, rfl, h'⟩
    refine ⟨l + k, power_add l k x, fun i h1 h2 => ?_⟩
    by_cases h3 : min 0 k < i ∧ i ≤ max 0 k
    · exact h i h3.1 h3.2
    · have h4 := h' (i - k) (by omega) (by omega)
      rwa [← power_add, sub_add_cancel] at h4

theorem measurable_near [MeasurableEq X] {C : Set X} (hC : MeasurableSet C) : Measurable fun q : X × X => Near T C q.1 q.2 := by
  refine Measurable.exists fun k => (((power T k).measurable.comp measurable_fst).eq measurable_snd).and ?_
  refine Measurable.forall fun i => measurable_const.imp (measurable_const.imp ?_)
  exact (hC.mem.comp ((power T i).measurable.comp measurable_fst)).not

/-- If markers belong to `C`, then the classes are finite. -/
theorem finite_near (hS : IsMarker T N S) {C : Set X} (hSC : S ⊆ C) (x : X) : {y | Near T C x y}.Finite := by
  refine ((Set.finite_Icc (-(2 * N : ℤ)) (2 * N)).image fun k => power T k x).subset ?_
  rintro _ ⟨k, rfl, h⟩
  refine ⟨k, ?_, rfl⟩
  obtain ⟨a, h1, h2⟩ := hS.near (power T N x)
  obtain ⟨b, h3, h4⟩ := hS.near (power T (-N) x)
  rw [← power_add] at h2 h4
  rw [abs_lt] at h1 h3
  rw [mem_Icc]
  constructor
  · by_contra! h5
    exact h (b + -N) (by omega) (by omega) (hSC h4)
  · by_contra! h5
    exact h (a + N) (by omega) (by omega) (hSC h2)

/-- **The orbit relation is hyperfinite.** -/
theorem hyperfinite_orbits [StandardBorelSpace X] [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) (h : Aperiodic T) :
    Hyperfinite μ fun x y => ∃ k : ℤ, power T k x = y := by
  have h1 : ∀ k : ℕ, ∃ S, IsMarker T (2 ^ (k + 1)) S := fun k => exists_marker hT h (Nat.one_lt_two_pow (by omega))
  choose S hS using h1
  let C : ℕ → Set X := fun n => ⋃ k ≥ n, S k
  have hC : ∀ n, MeasurableSet (C n) := fun n => MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => (hS k).measurable
  have hCmono : ∀ {m n}, m ≤ n → C n ⊆ C m := fun hmn x hx => by
    obtain ⟨k, hk, h2⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨k, hmn.trans hk, h2⟩
  have hSC : ∀ n, S n ⊆ C n := fun n x hx => mem_iUnion₂.2 ⟨n, le_rfl, hx⟩
  -- almost no point lies in infinitely many of the sets
  have hsum : ∑' k, μ (S k) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 1)) ?_ (tsum_le_tsum fun k => ?_)
    · rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
      exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 two_ne_zero) ENNReal.ofNat_ne_top
    · have h2 := (hS k).mul_measure_le hT
      rw [measure_univ] at h2
      rw [← ENNReal.inv_pow, ← one_div, ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by finiteness)), mul_comm]
      exact_mod_cast h2
  let Z₀ : Set X := ⋂ n, C n
  have hZ₀ : MeasurableSet Z₀ := MeasurableSet.iInter hC
  have hZ₀0 : μ Z₀ = 0 := by
    have h2 := measure_limsup_atTop_eq_zero hsum
    rwa [Filter.limsup_eq_iInf_iSup_of_nat] at h2
  refine ⟨⋃ i : ℤ, power T i ⁻¹' Z₀, MeasurableSet.iUnion fun i => (power T i).measurable hZ₀, ?_, ?_, fun n => Near T (C n),
    fun n => near_equivalence T _, fun n => measurable_near (hC n), fun n x => finite_near (hS n) (hSC n) x, ?_, ?_⟩
  · refine measure_iUnion_null fun i => ?_
    rw [(measurePreserving_power hT i).measure_preimage hZ₀.nullMeasurableSet, hZ₀0]
  · rintro x _ ⟨k, rfl⟩
    simp only [mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨i - k, by rwa [← power_add, sub_add_cancel]⟩
    · rintro ⟨i, hi⟩; exact ⟨i + k, by rwa [power_add]⟩
  · rintro n x y ⟨k, h2, h3⟩
    exact ⟨k, h2, fun i h4 h5 h6 => h3 i h4 h5 (hCmono (Nat.le_succ n) h6)⟩
  · intro x hx y
    constructor
    · rintro ⟨k, rfl⟩
      -- a level that works for all points between `x` and `y`
      have h2 : ∀ i : ℤ, ∃ n, power T i x ∉ C n := fun i => by
        by_contra! h3
        exact hx (mem_iUnion.2 ⟨i, mem_iInter.2 h3⟩)
      choose n hn using h2
      obtain ⟨m, hm⟩ := (((Set.finite_Icc (min 0 k) (max 0 k)).image n).bddAbove)
      refine ⟨m, k, rfl, fun i h3 h4 h5 => hn i (hCmono (hm ⟨i, ⟨h3.le, h4⟩, rfl⟩) h5)⟩
    · rintro ⟨n, k, h2, -⟩; exact ⟨k, h2⟩

/-- **Section 10.2.** The connectedness relation of the graph in Proposition 3 is hyperfinite. -/
theorem powerGraph_hyperfinite [StandardBorelSpace X] [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) (h : Aperiodic T) {r : ℕ}
    (hr : 0 < r) : Hyperfinite μ (powerGraph T r).Reachable := by
  have h1 : (powerGraph T r).Reachable = fun x y => ∃ k : ℤ, power T k x = y := by
    funext x y; exact propext (powerGraph_reachable h hr)
  rw [h1]; exact hyperfinite_orbits hT h

end Paper10
