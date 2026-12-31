import Paper10.PropTen
import Paper10.TheoremAa

/-!
# Paper 10: Theorem A(b) (Section 8)

If the measure has an atom, then almost all points lie in one finite component, and Tutte's theorem gives the matching. Otherwise either
(2) holds for some `c < 1`, and part (a) applies, or Proposition 10 does.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} {G : SimpleGraph X} {η : ℝ}

/-- All points of a component have the same measure. So a finite set of them has the measure `n μ {x}`, where `n` is its size. -/
theorem measure_finite_class [MeasurableSingletonClass X] (R : MPRel μ) {x : X} {S : Set X} (hS : S.Finite) (h : ∀ y ∈ S, R.r x y) :
    μ S = S.ncard * μ {x} := by
  have h1 : S = ⋃ y ∈ hS.toFinset, {y} := by ext y; simp
  rw [ncard_eq_toFinset_card S hS]
  conv_lhs => rw [h1]
  rw [measure_biUnion_finset (fun y _ z _ hyz => Set.disjoint_singleton.2 hyz) fun y _ => measurableSet_singleton y,
    Finset.sum_congr rfl fun y hy => R.measure_singleton_eq (h y (hS.mem_toFinset.1 hy)), Finset.sum_const, nsmul_eq_mul]

/-- The case of a measure with an atom. -/
theorem exists_perfect_of_atom [StandardBorelSpace X] [IsProbabilityMeasure μ] (hG : R.IsGraph G) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (h1 : Expands μ G c₀) (hη : 0 ≤ η) (hgap : TutteGap μ G η) {x : X} (hx : μ {x} ≠ 0) :
    ∃ m : X → X, IsMatching G m ∧ Measurable m ∧ ∀ᵐ x ∂μ, m x ≠ x := by
  set C : Set X := {y | G.Reachable x y} with hC
  have hrel : ∀ y ∈ C, R.r x y := fun y hy => hG.reachable hy
  -- the component of the atom is finite
  have hCf : C.Finite := by
    by_contra h
    exact measure_ne_top μ C ((show C.Infinite from h).meas_eq_top ⟨μ {x}, hx, fun y hy => (R.measure_singleton_eq (hrel y hy)).ge⟩)
  have hcl : ∀ y ∈ C, ∀ z, G.Adj y z → z ∉ (∅ : Set X) → z ∈ C := fun y hy z e _ => SimpleGraph.Reachable.trans hy e.reachable
  -- by expansion it contains almost every point
  have h2 : μ Cᶜ = 0 := by
    have h3 := h1 C hCf.measurableSet
    have h4 : cut μ G C Cᶜ = 0 := by
      rw [cut]
      refine (setLIntegral_congr_fun hCf.measurableSet fun y hy => ?_).trans (lintegral_zero)
      have h5 : G.neighborSet y ∩ Cᶜ = ∅ := eq_empty_of_forall_notMem fun z hz => hz.2 (hcl y hy z hz.1 (notMem_empty z))
      rw [h5, encard_empty]; rfl
    rw [h4] at h3
    have h5 : μ C ≠ 0 := fun h => hx (measure_mono_null (singleton_subset_iff.2 (SimpleGraph.Reachable.refl x)) h)
    rcases mul_eq_zero.1 (nonpos_iff_eq_zero.1 h3) with h6 | h6
    · rcases mul_eq_zero.1 h6 with h7 | h7
      · exact absurd h7 (ENNReal.ofReal_pos.2 hc₀).ne'
      · exact absurd h7 h5
    · exact h6
  -- Tutte's condition
  obtain ⟨m, hm, hmC, hmout⟩ := tutte_set hCf (G := G) (by
    intro S hS
    have h3 : (oddComps G (Cᶜ ∪ S)).ncard = {K | K ∈ oddComps G S ∧ K ⊆ C}.ncard := by
      have := oddCount_eq (G := G) (A := ∅) (B := S) (K := C) (S := S) hcl (empty_subset S) (inter_eq_left.2 hS)
      rwa [oddCount] at this
    rw [h3]
    set 𝒦 := {K | K ∈ oddComps G S ∧ K ⊆ C} with h𝒦
    have hSm : MeasurableSet S := (hCf.subset hS).measurableSet
    have hUC : ⋃₀ 𝒦 ⊆ C := sUnion_subset fun K hK => hK.2
    have hUm : MeasurableSet (⋃₀ 𝒦) := (hCf.subset hUC).measurableSet
    have hfam : R.IsFam 𝒦 := isFam_of_subset hG hSm (fun K hK => oddComps_subset hK.1) hUm
    obtain ⟨φ, hφ⟩ := exists_measurableEmbedding_real X
    obtain ⟨T, hTs, hT, hT1⟩ := hfam.exists_transversal hφ.injective hφ.measurable
    have hTC : T ⊆ C := hTs.trans hUC
    have h4 : 𝒦.ncard ≤ T.ncard := by
      -- one point in each component
      have h5 : ∀ K, ∃ t, K ∈ 𝒦 → t ∈ K ∧ t ∈ T := fun K => by
        by_cases hK : K ∈ 𝒦
        · obtain ⟨t, ht, -⟩ := hT1 K hK; exact ⟨t, fun _ => ht⟩
        · exact ⟨x, fun h => absurd h hK⟩
      choose t ht using h5
      refine ncard_le_ncard_of_injOn t (fun K hK => (ht K hK).2) ?_ (hCf.subset hTC)
      intro K hK K' hK' h5
      exact hfam.eq_of_mem hK hK' (ht K hK).1 (h5 ▸ (ht K' hK').1)
    have h5 := hgap S hSm 𝒦 (fun K hK => hK.1) hUm
    rw [hfam.count_eq_measure hT hTs hT1] at h5
    have h6 : μ.real T ≤ μ.real S := by
      have : 0 ≤ η * μ.real (S ∪ ⋃₀ 𝒦)ᶜ * μ.real (S ∪ ⋃₀ 𝒦) := by positivity
      change μ.real T ≤ _ at h5
      linarith
    rw [measureReal_def, measureReal_def, measure_finite_class R (hCf.subset hTC) fun y hy => hrel y (hTC hy),
      measure_finite_class R (hCf.subset hS) fun y hy => hrel y (hS hy), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast] at h6
    have h7 : 0 < (μ {x}).toReal := ENNReal.toReal_pos hx (measure_ne_top _ _)
    exact h4.trans (by exact_mod_cast le_of_mul_le_mul_right h6 h7))
  refine ⟨m, hm, ?_, ?_⟩
  · refine measurable_id.measurable_of_countable_ne (hCf.countable.mono fun y hy => ?_)
    by_contra h
    exact hy (hmout y h).symm
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with y hy
    exact (hmC y (by rwa [mem_compl_iff, not_not] at hy)).2

/-- **The third moment is used only for part (a)** (Section 10.1). If (1) and (3) hold, then (2) holds for some `c < 1`, or there is a Borel
matching that covers almost every vertex. Nothing is assumed about the moments of the degree. -/
theorem strict_or_matching [StandardBorelSpace X] [IsProbabilityMeasure μ] {h : ℕ → PartialEquiv X X} (hG : IsGivenBy G μ h)
    (hfin : ∀ x, (G.neighborSet x).Finite) {c₀ : ℝ} (hc₀ : 0 < c₀) (h1 : Expands μ G c₀) (hη : 0 < η) (h3 : TutteGap μ G η) :
    (∃ c < 1, StrictTutte μ G c) ∨ ∃ m : X → X, IsMatching G m ∧ Measurable m ∧ ∀ᵐ x ∂μ, m x ≠ x := by
  by_cases h0 : ∀ x, μ {x} = 0
  · by_cases h2 : ∃ c < 1, StrictTutte μ G c
    · exact .inl h2
    · push Not at h2
      exact .inr (proposition10 hG hfin h0 hη h3 h2).2
  · push Not at h0
    obtain ⟨x, hx⟩ := h0
    exact .inr (exists_perfect_of_atom (hG.isGraph hfin) hc₀ h1 hη.le h3 hx)

/-- **Theorem A(b) (measurable perfect matchings).** Let `G` be a locally finite graph that is given by countably many Borel
isomorphisms `h i` between Borel subsets that preserve `μ`. If `G` satisfies edge expansion (1) with a constant `c₀ > 0`, the degree has
a finite third moment, and (3) holds with a constant `η > 0`, then `G` has a Borel matching that covers almost every vertex. -/
theorem theoremA_b [StandardBorelSpace X] [IsProbabilityMeasure μ] {h : ℕ → PartialEquiv X X} (hG : IsGivenBy G μ h)
    (hfin : ∀ x, (G.neighborSet x).Finite) {c₀ : ℝ} (hc₀ : 0 < c₀) (h1 : Expands μ G c₀) (hdeg : ∫⁻ x, (deg G x : ℝ≥0∞) ^ 3 ∂μ ≠ ∞)
    (hη : 0 < η) (h3 : TutteGap μ G η) : ∃ m : X → X, IsMatching G m ∧ Measurable m ∧ ∀ᵐ x ∂μ, m x ≠ x := by
  rcases strict_or_matching hG hfin hc₀ h1 hη h3 with ⟨c, hc, h2⟩ | h2
  · exact theoremA_a hG hfin hc₀ h1 hdeg hc h2
  · exact h2

end Paper10
