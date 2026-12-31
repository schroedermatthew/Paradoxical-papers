import Paper10.Defs
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith

/-!
# Paper 10: representatives, infinite components and atomless measures (Sections 1.1 and 5)

A Borel set of pairwise disjoint finite sets has a Borel set of representatives. Under (2) almost every component is infinite, and
the measure has no atoms. In an atomless finite measure every value below the total is attained on a Borel set.
-/

namespace Paper10

open MeasureTheory Set Function Filter
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X]

/-- A finite measure without point masses takes every value between `0` and `ρ(A)` on Borel subsets of `A`. -/
theorem exists_subset_measureReal_eq {ρ : Measure X} [IsFiniteMeasure ρ] (hρ : ∀ x, ρ {x} = 0) {φ : X → ℝ} (hφ : Injective φ)
    (hφm : Measurable φ) {A : Set X} (hA : MeasurableSet A) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ ρ.real A) :
    ∃ B ⊆ A, MeasurableSet B ∧ ρ.real B = r := by
  rcases h1.eq_or_lt with rfl | h1
  · exact ⟨A, subset_rfl, hA, rfl⟩
  rcases h0.eq_or_lt with rfl | h0
  · exact ⟨∅, empty_subset _, MeasurableSet.empty, by simp⟩
  -- the distribution function of the values of `φ` on `A` is continuous
  set ν := (ρ.restrict A).map φ with hν
  have hsing : ∀ t, ν {t} = 0 := by
    intro t
    rw [hν, Measure.map_apply hφm (measurableSet_singleton t)]
    rcases (φ ⁻¹' {t}).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h]; simp
    · have h2 : φ ⁻¹' {t} = {x} := by
        ext y; exact ⟨fun hy => hφ (hy.trans hx.symm), fun hy => by rw [mem_singleton_iff.1 hy]; exact hx⟩
      rw [h2]
      exact nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans (hρ x).le)
  have : NullSingletonClass ν := ⟨hsing⟩
  have hF : Continuous fun t : ℝ => ν.real (Iic t) := by
    rw [continuous_iff_continuousAt]
    intro t
    have h2 := (integrableOn_const (μ := ν) (s := Iic (t + 1)) (C := (1 : ℝ)) (by finiteness)).continuousOn_Iic_primitive_Iic
    simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at h2
    exact h2.continuousAt (Iic_mem_nhds (by linarith))
  have htop : Tendsto (fun t : ℝ => ν.real (Iic t)) atTop (𝓝 (ν.real univ)) := by
    exact (ENNReal.tendsto_toReal (by finiteness)).comp (tendsto_measure_Iic_atTop ν)
  have hbot : Tendsto (fun n : ℕ => ν.real (Iic (-(n : ℝ)))) atTop (𝓝 0) := by
    have h2 : ⋂ n : ℕ, Iic (-(n : ℝ)) = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨n, hn⟩ := exists_nat_gt (-x)
      have := mem_Iic.1 (mem_iInter.1 hx n)
      linarith
    have h3 := tendsto_measure_iInter_atTop (μ := ν) (s := fun n : ℕ => Iic (-(n : ℝ)))
      (fun n => measurableSet_Iic.nullMeasurableSet) (fun a b hab => Iic_subset_Iic.2 (by simpa using hab)) ⟨0, by finiteness⟩
    rw [h2, measure_empty] at h3
    have h4 := (ENNReal.tendsto_toReal (by finiteness)).comp h3
    rwa [ENNReal.toReal_zero] at h4
  have htot : ν.real univ = ρ.real A := by
    rw [measureReal_def, hν, Measure.map_apply hφm MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]; rfl
  obtain ⟨t, ht⟩ : r ∈ range fun t : ℝ => ν.real (Iic t) := by
    refine mem_range_of_exists_le_of_exists_ge hF ?_ ?_
    · obtain ⟨n, hn⟩ := (hbot.eventually_lt_const h0).exists
      exact ⟨_, hn.le⟩
    · exact ((htop.eventually_const_lt (htot ▸ h1)).exists).imp fun _ h => h.le
  refine ⟨A ∩ φ ⁻¹' Iic t, inter_subset_left, hA.inter (hφm measurableSet_Iic), ?_⟩
  rw [← ht]
  simp only [hν, measureReal_def]
  rw [Measure.map_apply hφm measurableSet_Iic, Measure.restrict_apply (hφm measurableSet_Iic), inter_comm]

variable {μ : Measure X} {R : MPRel μ} {φ : X → ℝ} {G : SimpleGraph X} {A : Set X}

/-- A Borel set of pairwise disjoint finite sets has a Borel set of representatives: take the least point of every member. -/
theorem MPRel.IsFam.exists_transversal [MeasurableEq X] {𝒦 : Set (Set X)} (h : R.IsFam 𝒦) (hφ : Injective φ) (hφm : Measurable φ) :
    ∃ T ⊆ ⋃₀ 𝒦, MeasurableSet T ∧ ∀ K ∈ 𝒦, ∃! x, x ∈ K ∧ x ∈ T := by
  refine ⟨{x | x ∈ ⋃₀ 𝒦 ∧ ∀ y, R.r x y → (∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K) → φ x ≤ φ y}, fun x hx => hx.1, ?_, fun K hK => ?_⟩
  · refine (h.measurableSet_sUnion.mem.and (R.measurable_forall (Q := fun x y => (∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K) → φ x ≤ φ y)
      measurable_id (h.measurable.imp ?_))).setOf
    exact measurableSet_setOfPred.1 (measurableSet_le (hφm.comp measurable_fst) (hφm.comp measurable_snd))
  · obtain ⟨x, hx, hmin⟩ := (h.finite K hK).exists_minimalFor φ K (h.nonempty K hK)
    have hle : ∀ y ∈ K, φ x ≤ φ y := fun y hy => (le_total (φ x) (φ y)).elim id fun h1 => hmin hy h1
    refine ⟨x, ⟨hx, ⟨K, hK, hx⟩, fun y _ ⟨L, hL, h1, h2⟩ => hle y (h.eq_of_mem hL hK h1 hx ▸ h2)⟩, fun y ⟨hy, _, h1⟩ => ?_⟩
    exact hφ (le_antisymm (h1 x (h.rel K hK y hy x hx) ⟨K, hK, hy, hx⟩) (hle y hy))

/-- If a family has measure zero, then so has its union. -/
theorem MPRel.IsFam.measure_sUnion_eq_zero [MeasurableEq X] {𝒦 : Set (Set X)} (h : R.IsFam 𝒦) (hφ : Injective φ) (hφm : Measurable φ)
    (h0 : count μ 𝒦 = 0) : μ (⋃₀ 𝒦) = 0 := by
  obtain ⟨T, h1, h2, h3⟩ := h.exists_transversal hφ hφm
  have h4 : ∀ᵐ x ∂μ, x ∉ T := measure_eq_zero_iff_ae_notMem.1 (by rw [← h.count_eq_measure h2 h1 h3, h0])
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [R.ae_class h4] with x hx ⟨K, hK, hxK⟩
  obtain ⟨y, ⟨hy, hyT⟩, -⟩ := h3 K hK
  exact hx y (h.rel K hK x hxK y hy) hyT

section Unions

variable [MeasurableEq X] {F : X → Set X}

/-- The union of pairwise disjoint sets `F x`, `x ∈ B`, has the measure `∫_B |F x| dμ(x)`. -/
theorem MPRel.measure_biUnion (R : MPRel μ) (hF : Measurable fun q : X × X => q.2 ∈ F q.1) (hr : ∀ x y, y ∈ F x → R.r x y)
    (hd : ∀ x x' y, y ∈ F x → y ∈ F x' → x = x') {B : Set X} (hB : MeasurableSet B) :
    μ {y | ∃ x ∈ B, y ∈ F x} = ∫⁻ x in B, ((F x).encard : ℝ≥0∞) ∂μ := by
  classical
  let f : X → X → ℝ≥0∞ := fun x y => if x ∈ B ∧ y ∈ F x then 1 else 0
  have hf : Measurable fun q : X × X => f q.1 q.2 := Measurable.ite
    ((hB.mem.comp measurable_fst).and hF).setOf measurable_const measurable_const
  have h0 : ∀ x y, ¬R.r x y → f x y = 0 := fun x y h => ite_eq_right fun h' => h (hr x y h'.2)
  have h1 : ∀ x, ∑' y, f x y = B.indicator (fun x => ((F x).encard : ℝ≥0∞)) x := by
    intro x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx, ← ENNReal.tsum_set_one, tsum_subtype (F x) fun _ => (1 : ℝ≥0∞)]
      refine tsum_congr fun y => ?_
      simp only [f, indicator_apply, hx, true_and]
    · rw [indicator_of_notMem hx, tsum_eq_zero_iff]
      exact fun y => ite_eq_right fun h => hx h.1
  have hY : MeasurableSet {y | ∃ x ∈ B, y ∈ F x} := R.measurableSet_exists (F := fun x => {y | x ∈ B ∧ y ∈ F x})
    ((hB.mem.comp measurable_fst).and hF) fun x y h => hr x y h.2
  have h2 : ∀ y, ∑' x, f x y = {y | ∃ x ∈ B, y ∈ F x}.indicator (fun _ => (1 : ℝ≥0∞)) y := by
    intro y
    by_cases hy : ∃ x ∈ B, y ∈ F x
    · rw [indicator_of_mem (show y ∈ {y | ∃ x ∈ B, y ∈ F x} from hy)]
      obtain ⟨x, hx, hxy⟩ := hy
      rw [tsum_eq_single x]
      · exact ite_eq_left ⟨hx, hxy⟩
      · exact fun x' hne => ite_eq_right fun h => hne (hd _ _ _ h.2 hxy)
    · rw [indicator_of_notMem (show y ∉ {y | ∃ x ∈ B, y ∈ F x} from hy), tsum_eq_zero_iff]
      exact fun x => ite_eq_right fun h => hy ⟨x, h⟩
  have h3 := R.lemma1 f hf h0
  rw [lintegral_congr h1, lintegral_congr h2, lintegral_indicator hB, lintegral_indicator hY, setLIntegral_const, one_mul] at h3
  exact h3.symm

/-- If the measure has no atoms, then the union of some of the pairwise disjoint sets `F x` has half the measure of the union of all
of them. -/
theorem MPRel.exists_half_union [IsFiniteMeasure μ] (R : MPRel μ) (hφ : Injective φ) (hφm : Measurable φ) (h0 : ∀ x, μ {x} = 0)
    (hF : Measurable fun q : X × X => q.2 ∈ F q.1) (hr : ∀ x y, y ∈ F x → R.r x y) (hd : ∀ x x' y, y ∈ F x → y ∈ F x' → x = x') :
    ∃ B, MeasurableSet B ∧ μ.real {y | ∃ x ∈ B, y ∈ F x} = μ.real {y | ∃ x, y ∈ F x} / 2 := by
  -- the measure of the union as a function of `B`
  let ρ : Measure X := μ.withDensity fun x => ((F x).encard : ℝ≥0∞)
  have hρ : ∀ B, MeasurableSet B → ρ B = μ {y | ∃ x ∈ B, y ∈ F x} := fun B hB => by
    rw [R.measure_biUnion hF hr hd hB]; exact withDensity_apply _ hB
  have : IsFiniteMeasure ρ := ⟨by rw [hρ univ MeasurableSet.univ]; exact measure_lt_top μ _⟩
  have hρ0 : ∀ x, ρ {x} = 0 := fun x => by
    rw [show ρ {x} = ∫⁻ y in {x}, ((F y).encard : ℝ≥0∞) ∂μ from withDensity_apply _ (measurableSet_singleton x)]
    exact setLIntegral_measure_zero _ _ (h0 x)
  obtain ⟨B, -, h1, h2⟩ := exists_subset_measureReal_eq hρ0 hφ hφm (A := univ) MeasurableSet.univ (r := ρ.real univ / 2)
    (by positivity) (half_le_self measureReal_nonneg)
  refine ⟨B, h1, ?_⟩
  have h3 : ρ.real univ = μ.real {y | ∃ x, y ∈ F x} := by
    rw [measureReal_def, hρ _ MeasurableSet.univ]; simp only [mem_univ, true_and]; rfl
  have h4 : ρ.real B = μ.real {y | ∃ x ∈ B, y ∈ F x} := by rw [measureReal_def, hρ _ h1]; rfl
  rw [← h4, h2, h3]

/-- If the measure has no atoms, then every Borel family has a Borel subfamily whose union has half the measure. -/
theorem MPRel.IsFam.exists_half [IsFiniteMeasure μ] {𝒦 : Set (Set X)} (h : R.IsFam 𝒦) (hφ : Injective φ) (hφm : Measurable φ)
    (h0 : ∀ x, μ {x} = 0) : ∃ 𝒥 ⊆ 𝒦, MeasurableSet (⋃₀ 𝒥) ∧ μ.real (⋃₀ 𝒥) = μ.real (⋃₀ 𝒦) / 2 := by
  obtain ⟨T, hT, hTm, hT1⟩ := h.exists_transversal hφ hφm
  -- one point is chosen in each member
  let F : X → Set X := fun x => {y | x ∈ T ∧ ∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K}
  have hF : Measurable fun q : X × X => q.2 ∈ F q.1 := (hTm.mem.comp measurable_fst).and h.measurable
  have hr : ∀ x y, y ∈ F x → R.r x y := fun x y ⟨_, K, hK, hx, hy⟩ => h.rel K hK x hx y hy
  obtain ⟨B, hB, h1⟩ := R.exists_half_union hφ hφm h0 hF hr fun x x' y ⟨hx, K, hK, hxK, hyK⟩ ⟨hx', L, hL, hxL, hyL⟩ => by
    obtain rfl := h.eq_of_mem hK hL hyK hyL
    exact (hT1 K hK).unique ⟨hxK, hx⟩ ⟨hxL, hx'⟩
  have h2 : ⋃₀ {K | K ∈ 𝒦 ∧ ∃ x ∈ B, x ∈ T ∧ x ∈ K} = {y | ∃ x ∈ B, y ∈ F x} := by
    ext y
    constructor
    · rintro ⟨K, ⟨hK, x, hxB, hxT, hxK⟩, hy⟩; exact ⟨x, hxB, hxT, K, hK, hxK, hy⟩
    · rintro ⟨x, hxB, hxT, K, hK, hxK, hy⟩; exact ⟨K, ⟨hK, x, hxB, hxT, hxK⟩, hy⟩
  have h3 : {y | ∃ x, y ∈ F x} = ⋃₀ 𝒦 := by
    ext y
    constructor
    · rintro ⟨x, -, K, hK, -, hy⟩; exact ⟨K, hK, hy⟩
    · rintro ⟨K, hK, hy⟩
      obtain ⟨x, ⟨hxK, hxT⟩, -⟩ := hT1 K hK
      exact ⟨x, hxT, K, hK, hxK, hy⟩
  refine ⟨{K | K ∈ 𝒦 ∧ ∃ x ∈ B, x ∈ T ∧ x ∈ K}, fun K hK => hK.1, ?_, by rw [h2, h1, h3]⟩
  rw [h2]
  exact R.measurableSet_exists (F := fun x => {y | x ∈ B ∧ y ∈ F x}) ((hB.mem.comp measurable_fst).and hF) fun x y h => hr x y h.2

end Unions

/-- Under (2) almost every component of `G` is infinite. -/
theorem ae_infinite [MeasurableEq X] [IsFiniteMeasure μ] (hG : R.IsGraph G) (hφ : Injective φ) (hφm : Measurable φ) {c : ℝ}
    (hc : c < 1) (hT : StrictTutte μ G c) : ∀ᵐ x ∂μ, {y | G.Reachable x y}.Infinite := by
  -- almost no point lies in a finite component with an odd number of vertices
  have h1 : μ (⋃₀ oddComps G ∅) = 0 := by
    refine (isFam_oddComps hG MeasurableSet.empty).measure_sUnion_eq_zero hφ hφm ?_
    have h2 := hT ∅ MeasurableSet.empty
    rw [measureReal_empty, mul_zero] at h2
    exact (ENNReal.toReal_eq_zero_iff _).1 (le_antisymm h2 ENNReal.toReal_nonneg) |>.resolve_right
      (omega_ne_top hG MeasurableSet.empty)
  -- take one point out of every finite component with an even number of vertices
  set ℰ : Set (Set X) := {K | K ∈ finComps G ∅ ∧ Even K.ncard} with hℰ
  have hU : ⋃₀ ℰ = {x | x ∉ (∅ : Set X) ∧ (comp G ∅ x).Finite ∧ Even (comp G ∅ x).ncard} := by
    ext x
    constructor
    · rintro ⟨K, ⟨hK, h2⟩, hx⟩
      obtain ⟨-, rfl⟩ := mem_finComps_iff hK hx
      obtain ⟨-, -, -, h3⟩ := hK
      exact ⟨notMem_empty x, h3, h2⟩
    · rintro ⟨h2, h3, h4⟩
      exact ⟨_, ⟨⟨x, h2, rfl, h3⟩, h4⟩, mem_comp_self⟩
  have hfam : R.IsFam ℰ := isFam_of_subset hG MeasurableSet.empty (fun K hK => hK.1)
    (by rw [hU]; exact measurableSet_card hG MeasurableSet.empty Even)
  obtain ⟨T, hTs, hTm, hT1⟩ := hfam.exists_transversal hφ hφm
  have hfam' := isFam_oddComps hG hTm
  obtain ⟨T', hTs', hTm', hT1'⟩ := hfam'.exists_transversal hφ hφm
  have h2 : μ T ≤ μ T' := by
    refine R.measure_le_of_injOn (S := fun x y => y ∈ comp G ∅ x) (measurable_comp hG MeasurableSet.empty)
      (fun x y h => rel_of_mem_comp hG MeasurableSet.empty h) hTm hTm' (fun x hx => ?_) (fun y _ x hx x' hx' h h' => ?_)
    · -- an odd number of vertices remains, so at least one odd component remains
      obtain ⟨K, hK, hxK⟩ := hTs hx
      have h3 := (mem_finComps_iff hK.1 hxK).2
      have h4 : K.Finite := hfam.finite K hK
      have h5 : Odd (K \ {x}).ncard := by
        have := ncard_sdiff_singleton_add_one hxK h4
        have h6 := hK.2
        rw [Nat.even_iff] at h6
        rw [Nat.odd_iff]
        omega
      have hcl : ∀ y ∈ K \ {x}, comp G T y ⊆ K \ {x} := by
        intro y hy z hz
        have h6 : z ∈ K := by
          have := comp_subset_comp (empty_subset T) y hz
          rw [h3] at hy ⊢
          rwa [comp_eq_of_mem hy.1] at this
        refine ⟨h6, fun h7 => ?_⟩
        have hyT : y ∉ T := fun h8 => hy.2 ((hT1 K hK).unique ⟨hy.1, h8⟩ ⟨hxK, hx⟩)
        exact notMem_of_mem_comp hyT hz (by rw [mem_singleton_iff.1 h7]; exact hx)
      obtain ⟨y, hy, h6⟩ := exists_odd_comp (h4.subset sdiff_subset) h5 hcl
      have hyT : y ∉ T := fun h8 => hy.2 ((hT1 K hK).unique ⟨hy.1, h8⟩ ⟨hxK, hx⟩)
      obtain ⟨z, ⟨hz, hzT⟩, -⟩ := hT1' (comp G T y) ⟨y, hyT, rfl, (h4.subset sdiff_subset).subset (hcl y hy), h6⟩
      exact ⟨z, hzT, h3 ▸ (hcl y hy hz).1⟩
    · have h3 : comp G ∅ x = comp G ∅ x' := by rw [← comp_eq_of_mem h, comp_eq_of_mem h']
      obtain ⟨K, hK, hxK⟩ := hTs hx
      have h4 := (mem_finComps_iff hK.1 hxK).2
      exact (hT1 K hK).unique ⟨hxK, hx⟩ ⟨by rw [h4, h3]; exact mem_comp_self, hx'⟩
  have h3 : μ T = 0 := by
    have h4 := hT T hTm
    rw [omega, hfam'.count_eq_measure hTm' hTs' hT1'] at h4
    have h5 : μ.real T ≤ μ.real T' := ENNReal.toReal_mono (by finiteness) h2
    have h6 : μ.real T ≤ c * μ.real T := h5.trans h4
    have h7 : (0 : ℝ) ≤ μ.real T := measureReal_nonneg
    have h8 : μ.real T = 0 := by nlinarith
    exact (measureReal_eq_zero_iff (by finiteness)).1 h8
  have h4 : μ (⋃₀ ℰ) = 0 := hfam.measure_sUnion_eq_zero hφ hφm (by rw [hfam.count_eq_measure hTm hTs hT1, h3])
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1, measure_eq_zero_iff_ae_notMem.1 h4] with x h5 h6
  rw [sUnion_oddComps] at h5
  rw [hU] at h6
  rw [← comp_empty x]
  intro h7
  rcases Nat.even_or_odd (comp G ∅ x).ncard with h8 | h8
  · exact h6 ⟨notMem_empty x, h7, h8⟩
  · exact h5 ⟨notMem_empty x, h7, h8⟩

/-- All points of a class have the same measure. -/
theorem MPRel.measure_singleton_eq [MeasurableSingletonClass X] (R : MPRel μ) {x y : X} (h : R.r x y) : μ {y} = μ {x} := by
  obtain ⟨n, h1, h2⟩ := R.iff.1 h
  rw [← (R.iso n).measure_image {x} (singleton_subset_iff.2 h1) (measurableSet_singleton x), image_singleton, h2]

/-- If almost every component is infinite, then a finite measure has no atoms. -/
theorem measure_singleton_eq_zero [MeasurableSingletonClass X] [IsFiniteMeasure μ] (hG : R.IsGraph G)
    (h : ∀ᵐ x ∂μ, {y | G.Reachable x y}.Infinite) (x : X) : μ {x} = 0 := by
  by_contra hx
  have h1 : {y | G.Reachable x y}.Infinite := by
    by_contra h2
    exact hx (measure_mono_null (singleton_subset_iff.2 h2) (ae_iff.1 h))
  exact measure_ne_top μ _ (h1.meas_eq_top ⟨μ {x}, hx, fun y hy => (R.measure_singleton_eq (hG.reachable hy)).ge⟩)

end Paper10
