import Paper10.Bounded

/-!
# Paper 10: formula (25) (proof of Proposition 10, second step)

`exists_better` is the comparison of `A` with the set `B` that contains in addition the sets `S_K`. `formula25` is formula (25).
-/

namespace Paper10

open MeasureTheory Set Function Filter
open scoped ENNReal Topology

variable {X : Type*} {G : SimpleGraph X} {A B K T : Set X} {L : ℕ} [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} [MeasurableEq X]
  {φ : X → ℝ} {η a : ℝ} [IsProbabilityMeasure μ]

/-- **The replacement of `A` by `B`.** If a nonempty set `S_K` with `o_K(S_K) ≥ |S_K|` is added to `A` for every small component `K` that
does not satisfy (24), then `δ` does not increase. These components have at most the measure `L μ(B \ A)`. -/
theorem exists_better (hG : R.IsGraph G) (hφ : Injective φ) (hφm : Measurable φ) (hA : MeasurableSet A) (L : ℕ) :
    ∃ B, MeasurableSet B ∧ deficit μ G B ≤ deficit μ G A ∧
      μ.real (⋃₀ (smallComps G L A \ critComps G L A)) ≤ L * (μ.real B - μ.real A) := by
  set 𝒥 := smallComps G L A \ critComps G L A with h𝒥
  have hJ : R.IsFam 𝒥 := isFam_noncritical hG hφ hφm hA
  have hS := isFam_smallComps (L := L) hG hA
  have hO := isFam_oddComps hG hA
  have hUm : MeasurableSet (⋃₀ 𝒥) := hJ.measurableSet_sUnion
  -- the choice of the sets `S_K`
  obtain ⟨c, hc, hviol⟩ := hJ.exists_choice hφ hφm (Q := Violates G) (fun K _ c c' h => violates_congr h) (fun c hc => by
      have h1 : {x | ∃ K ∈ 𝒥, x ∈ K ∧ Violates G K c} = ⋃₀ 𝒥 ∩ {x | ∃ K ∈ smallComps G L A, x ∈ K ∧ Violates G K c} := by
        ext x
        constructor
        · rintro ⟨K, hK, hx, h⟩; exact ⟨⟨K, hK, hx⟩, K, hK.1, hx, h⟩
        · rintro ⟨⟨K, hK, hx⟩, M, hM, hx', h⟩
          exact ⟨K, hK, hx, (hS.eq_of_mem hM hK.1 hx' hx) ▸ h⟩
      rw [h1]
      exact hUm.inter (measurableSet_violates hG hφ hφm hA hc))
    fun K hK => not_critical_iff.1 fun h => hK.2 ⟨hK.1, h⟩
  set S := ⋃₀ 𝒥 ∩ c ⁻¹' {1} with hSdef
  have hSm : MeasurableSet S := hUm.inter (hc (measurableSet_singleton 1))
  set B := A ∪ S with hB
  have hBm : MeasurableSet B := hA.union hSm
  have hUA : Disjoint A (⋃₀ 𝒥) := Set.disjoint_left.2 fun x hx ⟨K, hK, hxK⟩ => (mem_oddComps_iff hK.1.1 hxK).1 hx
  have hKS : ∀ K ∈ 𝒥, K ∩ S = K ∩ c ⁻¹' {1} := fun K hK => by
    ext x; exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ⟨K, hK, h.1⟩, h.2⟩⟩
  obtain ⟨TA, hTAs, hTA, hTA1⟩ := hO.exists_transversal hφ hφm
  obtain ⟨TB, hTBs, hTB, hTB1⟩ := (isFam_oddComps hG hBm).exists_transversal hφ hφm
  -- inside a member of `𝒥` there are at least `|S_K| + 1` odd components
  have h1 : μ (⋃₀ 𝒥 ∩ S) + μ (⋃₀ 𝒥 ∩ TA) ≤ μ (⋃₀ 𝒥 ∩ TB) := by
    refine hJ.measure_add_le hSm hTA hTB fun K hK => ?_
    have hKf := hJ.finite K hK
    have hcl := oddComps_closed hK.1.1
    have h2 : (K ∩ TA).ncard = 1 := by
      obtain ⟨x, hx, hx1⟩ := hTA1 K hK.1.1
      rw [ncard_eq_one]
      exact ⟨x, eq_singleton_iff_unique_mem.2 ⟨hx, hx1⟩⟩
    have h3 : B ∩ K = K ∩ c ⁻¹' {1} := by
      rw [← hKS K hK, hB, union_inter_distrib_right, (Set.disjoint_left.2 fun x hx hxK => Set.disjoint_left.1 hUA hx ⟨K, hK, hxK⟩ :
        Disjoint A K).inter_eq, empty_union, inter_comm]
    have h4 : oddCount G K (K ∩ c ⁻¹' {1}) = (K ∩ TB).ncard := by
      rw [oddCount_eq hcl subset_union_left h3]
      exact ncard_representatives (fun y hy z e hz => hcl y hy z e fun h5 => hz (.inl h5)) hTBs hTB1
    obtain ⟨-, h5⟩ := hviol K hK
    obtain ⟨-, -, -, -, hodd⟩ := hK.1.1
    have h6 := lt_oddCount hKf hodd inter_subset_left h5
    rw [hKS K hK, ← (hKf.subset inter_subset_left).cast_ncard_eq, ← (hKf.subset inter_subset_left).cast_ncard_eq,
      ← (hKf.subset inter_subset_left).cast_ncard_eq, h2, ← h4]
    exact_mod_cast h6
  -- the other components of `G - A` are also components of `G - B`
  have h2 : μ (TA \ ⋃₀ 𝒥) ≤ μ (TB \ ⋃₀ 𝒥) := by
    refine R.measure_le_of_injOn (S := fun x y => ∃ K ∈ oddComps G A, x ∈ K ∧ y ∈ K) hO.measurable
      (fun x y ⟨K, hK, hx, hy⟩ => hO.rel K hK x hx y hy) (hTA.diff hUm) (hTB.diff hUm) ?_ ?_
    · rintro x ⟨hx, hxU⟩
      obtain ⟨K, hK, hxK⟩ := hTAs hx
      have hKU : ∀ y ∈ K, y ∉ ⋃₀ 𝒥 := fun y hy ⟨M, hM, hyM⟩ => hxU ⟨M, hM, hO.eq_of_mem hK hM.1.1 hy hyM ▸ hxK⟩
      obtain ⟨hxA, hKx⟩ := mem_oddComps_iff hK hxK
      have hxB : x ∉ B := by
        rintro (h3 | h3)
        exacts [hxA h3, hKU x hxK h3.1]
      have hKB : K ∈ oddComps G B := by
        obtain ⟨-, -, -, hfin, hodd⟩ := hK
        refine ⟨x, hxB, Subset.antisymm ?_ ?_, hfin, hodd⟩
        · -- `B` does not meet `K`
          conv_lhs => rw [hKx]
          have h3 : comp G A x ⊆ comp G B x ∩ K := by
            refine comp_subset_of_closed ⟨mem_comp_self, hxK⟩ fun u hu v e hv => ?_
            have hvK : v ∈ K := by
              rw [hKx] at hu ⊢
              exact (adj_comp hxA hu.2 e).resolve_left hv
            refine ⟨(adj_comp hxB hu.1 e).resolve_left ?_, hvK⟩
            rintro (h4 | h4)
            exacts [hv h4, hKU v hvK h4.1]
          exact h3.trans inter_subset_left
        · conv_rhs => rw [hKx]
          exact comp_subset_comp subset_union_left x
      obtain ⟨y, ⟨hyK, hyT⟩, -⟩ := hTB1 K hKB
      exact ⟨y, ⟨hyT, hKU y hyK⟩, K, hK, hxK, hyK⟩
    · rintro y - x ⟨hx, -⟩ x' ⟨hx', -⟩ ⟨K, hK, hxK, hyK⟩ ⟨M, hM, hxM, hyM⟩
      obtain rfl := hO.eq_of_mem hK hM hyK hyM
      exact (hTA1 K hK).unique ⟨hxK, hx⟩ ⟨hxM, hx'⟩
  have h3 : ⋃₀ 𝒥 ∩ S = S := inter_eq_right.2 inter_subset_left
  have h4 : μ S + μ TA ≤ μ TB := by
    have h5 := measure_inter_add_sdiff (μ := μ) TA hUm
    have h6 := measure_inter_add_sdiff (μ := μ) TB hUm
    rw [inter_comm] at h5 h6
    rw [← h5, ← h6, ← add_assoc]
    rw [h3] at h1
    exact add_le_add h1 h2
  have h5 : μ.real S + μ.real TA ≤ μ.real TB := by
    rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_add (by finiteness) (by finiteness)]
    exact ENNReal.toReal_mono (by finiteness) h4
  have h6 : μ.real B = μ.real A + μ.real S := measureReal_union (hUA.mono_right inter_subset_left) hSm
  refine ⟨B, hBm, ?_, ?_⟩
  · rw [deficit, deficit, omega, omega, hO.count_eq_measure hTA hTAs hTA1, (isFam_oddComps hG hBm).count_eq_measure hTB hTBs hTB1, h6]
    change _ - μ.real TB ≤ _ - μ.real TA
    linarith
  · have h7 := hJ.measure_sUnion_le (T := S) hSm (L := L) (fun K hK => hK.1.2) fun K hK => by rw [hKS K hK]; exact (hviol K hK).1
    rw [h3] at h7
    rw [h6, add_sub_cancel_left, measureReal_def, measureReal_def]
    have h8 := ENNReal.toReal_mono (by finiteness) h7
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h8

/-- The measure `ρ` of the set of all points that belong neither to `A` nor to a member of `𝒦`. -/
noncomputable def rest (μ : Measure X) (G : SimpleGraph X) (L : ℕ) (A : Set X) : ℝ := μ.real (A ∪ ⋃₀ critComps G L A)ᶜ

/-- The points outside `A` and outside the small odd components. -/
theorem small_rest_le (hG : R.IsGraph G) (hφ : Injective φ) (hφm : Measurable φ) (hgap : TutteGap μ G η) (hA : MeasurableSet A)
    (hη : 0 ≤ η) (hL : 0 < L) :
    η * (μ.real A * μ.real (A ∪ ⋃₀ smallComps G L A)ᶜ) ≤ deficit μ G A + μ.real (A ∪ ⋃₀ smallComps G L A)ᶜ / L := by
  have hS := isFam_smallComps (L := L) hG hA
  have hO := isFam_oddComps hG hA
  set r := μ.real (A ∪ ⋃₀ smallComps G L A)ᶜ with hr
  -- the odd components with more than `L` vertices
  have hU : ⋃₀ (oddComps G A \ smallComps G L A) = ⋃₀ oddComps G A \ ⋃₀ smallComps G L A := by
    ext x
    constructor
    · rintro ⟨K, ⟨hK, hK'⟩, hx⟩; exact ⟨⟨K, hK, hx⟩, fun ⟨M, hM, hx'⟩ => hK' (hO.eq_of_mem hK hM.1 hx hx' ▸ hM)⟩
    · rintro ⟨⟨K, hK, hx⟩, h⟩; exact ⟨K, ⟨hK, fun h' => h ⟨K, h', hx⟩⟩, hx⟩
  have hM : R.IsFam (oddComps G A \ smallComps G L A) := isFam_of_subset hG hA (fun K hK => oddComps_subset hK.1)
    (by rw [hU]; exact hO.measurableSet_sUnion.diff hS.measurableSet_sUnion)
  have h1 : L * (count μ (oddComps G A \ smallComps G L A)).toReal ≤ r := by
    have h2 := hM.mul_count_le (L := L) hφ hφm fun K hK => by
      by_contra h3; exact hK.2 ⟨hK.1, (not_le.1 h3).le⟩
    have h3 : ⋃₀ (oddComps G A \ smallComps G L A) ⊆ (A ∪ ⋃₀ smallComps G L A)ᶜ := by
      rw [hU]
      rintro x ⟨⟨K, hK, hx⟩, h4⟩ (h5 | h5)
      exacts [(mem_oddComps_iff hK hx).1 h5, h4 h5]
    have h4 := ENNReal.toReal_mono (by finiteness) (h2.trans (measure_mono h3))
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h4
  have h2 := hgap A hA (smallComps G L A) (fun K hK => hK.1) hS.measurableSet_sUnion
  have h3 : (omega μ G A).toReal = (count μ (smallComps G L A)).toReal + (count μ (oddComps G A \ smallComps G L A)).toReal := by
    rw [omega, hO.count_add hφ hφm hS (fun K hK => hK.1) hM, ENNReal.toReal_add]
    · exact ne_top_of_le_ne_top (by finiteness) hS.count_le_sUnion
    · exact ne_top_of_le_ne_top (by finiteness) hM.count_le_sUnion
  have h4 : μ.real A ≤ μ.real (A ∪ ⋃₀ smallComps G L A) := measureReal_mono subset_union_left
  have h5 : η * (μ.real A * r) ≤ η * r * μ.real (A ∪ ⋃₀ smallComps G L A) := by
    rw [mul_assoc, mul_comm r]
    have h6 : 0 ≤ r := measureReal_nonneg
    gcongr
  have h6 : (count μ (oddComps G A \ smallComps G L A)).toReal ≤ r / L := by
    rw [le_div_iff₀ (by exact_mod_cast hL)]; linarith
  rw [deficit, h3]
  linarith

/-- The difference between `ω(A)` and the number of the members of `𝒦`. -/
theorem count_crit (hG : R.IsGraph G) (hφ : Injective φ) (hφm : Measurable φ) (hA : MeasurableSet A) (L : ℕ) :
    (omega μ G A).toReal - rest μ G L A ≤ (count μ (critComps G L A)).toReal ∧
      (count μ (critComps G L A)).toReal ≤ (omega μ G A).toReal := by
  have hC := isFam_critComps (L := L) hG hφ hφm hA
  have hO := isFam_oddComps hG hA
  have hU : ⋃₀ (oddComps G A \ critComps G L A) = ⋃₀ oddComps G A \ ⋃₀ critComps G L A := by
    ext x
    constructor
    · rintro ⟨K, ⟨hK, hK'⟩, hx⟩; exact ⟨⟨K, hK, hx⟩, fun ⟨M, hM, hx'⟩ => hK' (hO.eq_of_mem hK hM.1.1 hx hx' ▸ hM)⟩
    · rintro ⟨⟨K, hK, hx⟩, h⟩; exact ⟨K, ⟨hK, fun h' => h ⟨K, h', hx⟩⟩, hx⟩
  have hM : R.IsFam (oddComps G A \ critComps G L A) := isFam_of_subset hG hA (fun K hK => oddComps_subset hK.1)
    (by rw [hU]; exact hO.measurableSet_sUnion.diff hC.measurableSet_sUnion)
  have h3 : (omega μ G A).toReal = (count μ (critComps G L A)).toReal + (count μ (oddComps G A \ critComps G L A)).toReal := by
    rw [omega, hO.count_add hφ hφm hC (fun K hK => hK.1.1) hM, ENNReal.toReal_add]
    · exact ne_top_of_le_ne_top (by finiteness) hC.count_le_sUnion
    · exact ne_top_of_le_ne_top (by finiteness) hM.count_le_sUnion
  have h4 : (count μ (oddComps G A \ critComps G L A)).toReal ≤ rest μ G L A := by
    refine ENNReal.toReal_mono (by finiteness) (hM.count_le_sUnion.trans (measure_mono ?_))
    rw [hU]
    rintro x ⟨⟨K, hK, hx⟩, h4⟩ (h5 | h5)
    exacts [(mem_oddComps_iff hK hx).1 h5, h4 h5]
  have h5 : 0 ≤ (count μ (oddComps G A \ critComps G L A)).toReal := ENNReal.toReal_nonneg
  constructor <;> linarith

/-- **Formula (25).** -/
theorem formula25 (hG : R.IsGraph G) (hφ : Injective φ) (hφm : Measurable φ) (hη : 0 < η) (hgap : TutteGap μ G η) (ha : 0 < a)
    (hL : 4 / (η * a) < L) (hsup : ∀ κ > 0, ∃ θ > 0, ∀ B, MeasurableSet B → deficit μ G B ≤ θ → μ.real B ≤ a + κ) {A : ℕ → Set X}
    (hA : ∀ i, MeasurableSet (A i)) (hδ : Tendsto (fun i => deficit μ G (A i)) atTop (𝓝 0))
    (hlim : Tendsto (fun i => μ.real (A i)) atTop (𝓝 a)) :
    Tendsto (fun i => rest μ G L (A i)) atTop (𝓝 0) ∧ Tendsto (fun i => (count μ (critComps G L (A i))).toReal) atTop (𝓝 a) := by
  have hηa : 0 < η * a := by positivity
  have hL0 : (0 : ℝ) < L := lt_trans (by positivity) hL
  have hL1 : 1 / (L : ℝ) < η * a / 4 := by
    rw [div_lt_iff₀ hηa] at hL
    rw [div_lt_iff₀ hL0]
    linarith
  -- the points outside all small odd components
  set r : ℕ → ℝ := fun i => μ.real (A i ∪ ⋃₀ smallComps G L (A i))ᶜ with hr
  have hr0 : ∀ i, 0 ≤ r i := fun i => measureReal_nonneg
  have h1 : Tendsto r atTop (𝓝 0) := by
    have h2 : Tendsto (fun i => 4 / (η * a) * deficit μ G (A i)) atTop (𝓝 0) := by simpa using hδ.const_mul (4 / (η * a))
    refine squeeze_zero' (Eventually.of_forall hr0) ?_ h2
    filter_upwards [hlim.eventually_const_lt (show a / 2 < a by linarith)] with i hi
    have h3 := small_rest_le hG hφ hφm hgap (hA i) hη.le (by exact_mod_cast hL0 : 0 < L)
    change η * (μ.real (A i) * r i) ≤ _ + r i / L at h3
    have h4 : η * (a / 2 * r i) ≤ η * (μ.real (A i) * r i) := by have := hr0 i; gcongr
    have h5 : r i / L ≤ η * a / 4 * r i := by
      rw [div_eq_mul_one_div, mul_comm]
      exact mul_le_mul_of_nonneg_right hL1.le (hr0 i)
    rw [div_mul_eq_mul_div, le_div_iff₀ hηa]
    linarith
  -- the small odd components that do not satisfy (24)
  set j : ℕ → ℝ := fun i => μ.real (⋃₀ (smallComps G L (A i) \ critComps G L (A i))) with hj
  have h2 : Tendsto j atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hκ : 0 < ε / (4 * L) := by positivity
    obtain ⟨θ, hθ, hsupθ⟩ := hsup _ hκ
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hδ.eventually_lt_const hθ).and (hlim.eventually_const_lt (show a - ε / (4 * L) < a by linarith)))
    refine ⟨N, fun i hi => ?_⟩
    obtain ⟨h3, h4⟩ := hN i hi
    obtain ⟨B, hB, h5, h6⟩ := exists_better hG hφ hφm (hA i) L
    have h7 := hsupθ B hB (h5.trans h3.le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    calc j i ≤ L * (μ.real B - μ.real (A i)) := h6
      _ ≤ L * (ε / (4 * L) + ε / (4 * L)) := by gcongr; linarith
      _ = ε / 2 := by field_simp; ring
      _ < ε := by linarith
  have h3 : Tendsto (fun i => rest μ G L (A i)) atTop (𝓝 0) := by
    have h4 : Tendsto (fun i => r i + j i) atTop (𝓝 0) := by simpa using h1.add h2
    refine squeeze_zero (fun i => measureReal_nonneg) (fun i => ?_) h4
    refine (measureReal_mono fun x hx => ?_).trans (measureReal_union_le _ _)
    by_cases h5 : x ∈ ⋃₀ smallComps G L (A i)
    · obtain ⟨K, hK, hxK⟩ := h5
      exact .inr ⟨K, ⟨hK, fun h6 => hx (.inr ⟨K, h6, hxK⟩)⟩, hxK⟩
    · exact .inl fun h6 => h6.elim (fun h6 => hx (.inl h6)) h5
  refine ⟨h3, ?_⟩
  have h4 : Tendsto (fun i => (omega μ G (A i)).toReal) atTop (𝓝 a) := by
    have h5 : (fun i => (omega μ G (A i)).toReal) = fun i => μ.real (A i) - deficit μ G (A i) := by
      funext i; rw [deficit]; ring
    rw [h5]
    simpa using hlim.sub hδ
  have h5 : Tendsto (fun i => (omega μ G (A i)).toReal - rest μ G L (A i)) atTop (𝓝 a) := by simpa using h4.sub h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h5 h4 (fun i => (count_crit hG hφ hφm (hA i) L).1)
    fun i => (count_crit hG hφ hφm (hA i) L).2

end Paper10
