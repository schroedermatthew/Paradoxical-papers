import Paper10.FamilySum
import Paper10.PropThree
import Paper10.TheoremAb

/-!
# Paper 10: bounded degree and regular graphs (Section 9)

`tutteGap_of_strictTutte` is the comparison of the conditions (2) and (3) for graphs of bounded degree. `tutteGap_of_regular` gives (3)
for expanding regular graphs in which every finite odd set has at least as many outgoing edges as the degree, and `regular_matching` is
the matching theorem that follows. The last part treats regular graphs with two measurable sides.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} [MeasurableEq X] {G : SimpleGraph X} {A : Set X}
  {𝒦 : Set (Set X)} {d : ℕ} {c₀ : ℝ}

omit [MeasurableSpace X] [MeasurableEq X] in
/-- An edge that leaves a component of `G - A` ends in `A`. -/
theorem mem_of_leaves {K : Set X} (hK : K ∈ oddComps G A) {x y : X} (hx : x ∈ K) (e : G.Adj x y) (hy : y ∉ K) : y ∈ A := by
  obtain ⟨h1, h2⟩ := mem_oddComps_iff hK hx
  exact (adj_comp h1 (h2 ▸ hx) e).resolve_right fun h => hy (h2 ▸ h)

omit [MeasurableSpace X] [MeasurableEq X] in
theorem notMem_of_mem_sUnion (h𝒦 : 𝒦 ⊆ oddComps G A) {x : X} (hx : x ∈ ⋃₀ 𝒦) : x ∉ A := by
  obtain ⟨K, hK, hxK⟩ := hx
  exact (mem_oddComps_iff (h𝒦 hK) hxK).1

omit [MeasurableSpace X] [MeasurableEq X] in
/-- No edge joins the union of the components in `𝒦` to the set `R` of the other points outside `A`. -/
theorem no_edge (h𝒦 : 𝒦 ⊆ oddComps G A) {x y : X} (hx : x ∈ ⋃₀ 𝒦) (e : G.Adj x y) : y ∈ A ∪ ⋃₀ 𝒦 := by
  obtain ⟨K, hK, hxK⟩ := hx
  by_cases hy : y ∈ K
  · exact .inr ⟨K, hK, hy⟩
  · exact .inl (mem_of_leaves (h𝒦 hK) hxK e hy)

theorem cut_add_le (hG : R.IsGraph G) (hdeg : ∀ x, deg G x ≤ d) {B C : Set X} (hB : MeasurableSet B) (hBC : Disjoint B C) :
    cut μ G A B + cut μ G A C ≤ d * μ A := by
  rw [cut, cut, ← lintegral_add_left (measurable_cut_fun hG hB), ← setLIntegral_const]
  refine lintegral_mono fun x => ?_
  have h1 : (G.neighborSet x ∩ B).encard + (G.neighborSet x ∩ C).encard ≤ (G.neighborSet x).encard := by
    rw [← encard_union_eq (hBC.mono inter_subset_right inter_subset_right), ← inter_union_distrib_left]
    exact encard_le_encard inter_subset_left
  have h2 : ((G.neighborSet x).encard : ℝ≥0∞) ≤ d := by
    rw [encard_eq_deg hG]; exact_mod_cast hdeg x
  refine le_trans ?_ h2
  rw [← ENat.toENNReal_add]; exact ENat.toENNReal_le.2 h1

theorem cut_le (hG : R.IsGraph G) (hdeg : ∀ x, deg G x ≤ d) {B : Set X} (hB : MeasurableSet B) : cut μ G A B ≤ d * μ A :=
  le_self_add.trans (cut_add_le hG hdeg hB (disjoint_empty B))

/-- **Comparison in bounded degree.** If all degrees are at most `d`, then (1) and (2) imply (3) with
`η = (1 - c) c₀ / (c₀ + d)`. -/
theorem tutteGap_of_strictTutte [IsProbabilityMeasure μ] (hG : R.IsGraph G) (hdeg : ∀ x, deg G x ≤ d) (hc₀ : 0 < c₀)
    (h1 : Expands μ G c₀) {c : ℝ} (hc : c < 1) (h2 : StrictTutte μ G c) : TutteGap μ G ((1 - c) * c₀ / (c₀ + d)) := by
  intro A hA 𝒦 h𝒦 hOm
  set O := ⋃₀ 𝒦 with hO
  have hAO : Disjoint A O := Set.disjoint_right.2 fun x hx => notMem_of_mem_sUnion h𝒦 hx
  -- the edges from `O` to its complement end in `A`
  have h3 : ENNReal.ofReal c₀ * μ O * μ Oᶜ ≤ d * μ A := by
    refine (h1 O hOm).trans (le_trans ?_ (cut_le hG hdeg hOm))
    rw [cut_symm hG hA hOm, cut, cut]
    refine setLIntegral_mono' hOm fun x hx => ENat.toENNReal_le.2 (encard_le_encard fun y hy => ⟨hy.1, ?_⟩)
    exact (no_edge h𝒦 hx hy.1).resolve_right hy.2
  have h4 : c₀ * μ.real O * μ.real Oᶜ ≤ d * μ.real A := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) (measure_ne_top μ A)) h3
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc₀.le, ENNReal.toReal_natCast] at this
  have h5 : (count μ 𝒦).toReal ≤ c * μ.real A := by
    refine le_trans (ENNReal.toReal_mono (omega_ne_top hG hA) ?_) (h2 A hA)
    exact lintegral_mono fun x => tsum_comp_le_tsum_of_injective (inclusion_injective h𝒦)
      fun K : oddComps G A => (K : Set X).indicator (fun _ => ((K : Set X).encard : ℝ≥0∞)⁻¹) x
  -- the estimate for the set `R`
  have h6 : μ.real (A ∪ O)ᶜ * μ.real (A ∪ O) ≤ μ.real A + μ.real O * μ.real Oᶜ := by
    rw [measureReal_union hAO hOm, mul_add]
    refine add_le_add ?_ ?_
    · exact mul_le_of_le_one_left measureReal_nonneg measureReal_le_one
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (measureReal_mono (compl_subset_compl.2 subset_union_right)) measureReal_nonneg
  have h7 : c₀ * (μ.real (A ∪ O)ᶜ * μ.real (A ∪ O)) ≤ (c₀ + d) * μ.real A := by
    nlinarith [mul_le_mul_of_nonneg_left h6 hc₀.le]
  have hd : (0 : ℝ) < c₀ + d := by positivity
  have h8 : (1 - c) * c₀ / (c₀ + d) * μ.real (A ∪ O)ᶜ * μ.real (A ∪ O) ≤ (1 - c) * μ.real A := by
    rw [show (1 - c) * c₀ / (c₀ + d) * μ.real (A ∪ O)ᶜ * μ.real (A ∪ O) =
      (1 - c) * (c₀ * (μ.real (A ∪ O)ᶜ * μ.real (A ∪ O)) / (c₀ + d)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [div_le_iff₀ hd]; linarith
  linarith

/-- The calculation for regular graphs, for one set `𝒦` of odd components of `G - A` that all have at least `d` edges to `A`. -/
theorem gap_of_edgesOut [IsProbabilityMeasure μ] (hG : R.IsGraph G) (hd : 0 < d) (hreg : ∀ x, deg G x = d) (hc₀ : 0 ≤ c₀)
    (h1 : Expands μ G c₀) (hA : MeasurableSet A) (h𝒦 : 𝒦 ⊆ oddComps G A) (hOm : MeasurableSet (⋃₀ 𝒦))
    (hodd : ∀ K ∈ 𝒦, d ≤ (edgesOut G K).ncard) :
    (count μ 𝒦).toReal ≤ μ.real A - c₀ / d * μ.real (A ∪ ⋃₀ 𝒦)ᶜ * μ.real (A ∪ ⋃₀ 𝒦) := by
  have hfam : R.IsFam 𝒦 := isFam_of_subset hG hA (h𝒦.trans oddComps_subset) hOm
  set O := ⋃₀ 𝒦 with hO
  have hR : MeasurableSet (A ∪ O)ᶜ := (hA.union hOm).compl
  -- every member sends at least `d` edges to `A`
  have h2 : (d : ℝ≥0∞) * count μ 𝒦 ≤ cut μ G A O := by
    rw [cut_symm hG hA hOm]
    refine hfam.mul_count_le_lintegral (measurable_cut_fun hG hA) fun K hK => ?_
    have h3 : (d : ℝ≥0∞) ≤ ((edgesOut G K).encard : ℝ≥0∞) := by
      rw [← (finite_edgesOut hG.finite (hfam.finite K hK)).cast_ncard_eq]; exact_mod_cast hodd K hK
    rw [← tsum_edgesOut] at h3
    refine h3.trans (tsum_le_tsum fun x => ENat.toENNReal_le.2 (encard_le_encard fun y hy => ⟨hy.1, ?_⟩))
    exact mem_of_leaves (h𝒦 hK) x.2 hy.1 hy.2
  -- all edges from `R` to its complement end in `A`
  have h3 : ENNReal.ofReal c₀ * μ (A ∪ O)ᶜ * μ (A ∪ O) ≤ cut μ G A (A ∪ O)ᶜ := by
    have h4 := h1 _ hR
    rw [compl_compl] at h4
    refine h4.trans ?_
    rw [cut_symm hG hA hR, cut, cut]
    refine setLIntegral_mono' hR fun x hx => ENat.toENNReal_le.2 (encard_le_encard fun y hy => ⟨hy.1, ?_⟩)
    exact hy.2.resolve_right fun h => hx (no_edge h𝒦 h hy.1.symm)
  have h4 : (d : ℝ≥0∞) * count μ 𝒦 + ENNReal.ofReal c₀ * μ (A ∪ O)ᶜ * μ (A ∪ O) ≤ d * μ A :=
    (add_le_add h2 h3).trans (cut_add_le hG (fun x => (hreg x).le) hOm
      (Set.disjoint_right.2 fun x hx h => hx (.inr h)))
  have hcount : count μ 𝒦 ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top μ _) hfam.count_le_sUnion
  have h5 : d * (count μ 𝒦).toReal + c₀ * μ.real (A ∪ O)ᶜ * μ.real (A ∪ O) ≤ d * μ.real A := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) (measure_ne_top μ A)) h4
    rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hc₀, ENNReal.toReal_natCast] at this
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [le_sub_iff_add_le, show c₀ / d * μ.real (A ∪ O)ᶜ * μ.real (A ∪ O) = c₀ * μ.real (A ∪ O)ᶜ * μ.real (A ∪ O) / d by ring,
    ← mul_le_mul_iff_right₀ hd', mul_add, mul_div_cancel₀ _ hd'.ne']
  exact h5

/-- **Regular graphs.** Let `G` be regular of degree `d ≥ 1` and satisfy (1). If every finite set with an odd number of vertices has at
least `d` edges to its complement, then (3) holds with `η = c₀ / d`. -/
theorem tutteGap_of_regular [IsProbabilityMeasure μ] (hG : R.IsGraph G) (hd : 0 < d) (hreg : ∀ x, deg G x = d) (hc₀ : 0 ≤ c₀)
    (h1 : Expands μ G c₀) (hodd : ∀ K : Set X, K.Finite → Odd K.ncard → d ≤ (edgesOut G K).ncard) : TutteGap μ G (c₀ / d) :=
  fun _ hA _ h𝒦 hOm => gap_of_edgesOut hG hd hreg hc₀ h1 hA h𝒦 hOm fun K hK => by
    obtain ⟨_, _, _, h2, h3⟩ := h𝒦 hK; exact hodd K h2 h3

omit [MeasurableEq X] in
/-- **Regular graphs: the matching theorem.** An expanding regular graph of positive degree `d` in which every finite odd set has at least
`d` outgoing edges has a Borel matching that covers almost every vertex. -/
theorem regular_matching [StandardBorelSpace X] [IsProbabilityMeasure μ] {h : ℕ → PartialEquiv X X} (hG : IsGivenBy G μ h)
    (hfin : ∀ x, (G.neighborSet x).Finite) (hd : 0 < d) (hreg : ∀ x, deg G x = d) (hc₀ : 0 < c₀) (h1 : Expands μ G c₀)
    (hodd : ∀ K : Set X, K.Finite → Odd K.ncard → d ≤ (edgesOut G K).ncard) :
    ∃ m : X → X, IsMatching G m ∧ Measurable m ∧ ∀ᵐ x ∂μ, m x ≠ x := by
  refine theoremA_b hG hfin hc₀ h1 ?_ (div_pos hc₀ (by exact_mod_cast hd))
    (tutteGap_of_regular (hG.isGraph hfin) hd hreg hc₀.le h1 hodd)
  simp only [hreg, lintegral_const, measure_univ, mul_one]
  exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)

/-- **Regular graphs with two measurable sides.** If `G` is regular of positive degree and every edge joins `A` to its complement, then
the two sides have the same measure, and `ω(A) = μ(A)`. -/
theorem two_sides [IsFiniteMeasure μ] (hG : R.IsGraph G) (hd : 0 < d) (hreg : ∀ x, deg G x = d) (hA : MeasurableSet A)
    (h : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) : μ A = μ Aᶜ ∧ omega μ G A = μ A := by
  have h1 : cut μ G A Aᶜ = d * μ A := by
    rw [cut, ← setLIntegral_const]
    refine setLIntegral_congr_fun hA fun x hx => ?_
    have h2 : G.neighborSet x ∩ Aᶜ = G.neighborSet x := inter_eq_left.2 fun y hy => (h x y hy).1 hx
    simp only [h2, encard_eq_deg hG, hreg]
  have h2 : cut μ G Aᶜ A = d * μ Aᶜ := by
    rw [cut, ← setLIntegral_const]
    refine setLIntegral_congr_fun hA.compl fun x hx => ?_
    have h2 : G.neighborSet x ∩ A = G.neighborSet x := inter_eq_left.2 fun y hy => (h y x hy.symm).2 hx
    simp only [h2, encard_eq_deg hG, hreg]
  have h3 : μ A = μ Aᶜ := by
    rw [cut_symm hG hA hA.compl, h2] at h1
    exact ((ENNReal.mul_right_inj (by exact_mod_cast hd.ne') (ENNReal.natCast_ne_top d)).1 h1).symm
  refine ⟨h3, le_antisymm ((omega_le hG hA).trans h3.ge) ?_⟩
  exact h3.le.trans (measure_le_omega hG hA hA.compl (fun x hx => hx) fun x hx y e => (h y x e.symm).2 hx)

/-- So condition (2) fails for every `c < 1`. The measure of both sides is `1 / 2` on a probability space. -/
theorem not_strictTutte_of_two_sides [IsProbabilityMeasure μ] (hG : R.IsGraph G) (hd : 0 < d) (hreg : ∀ x, deg G x = d)
    (hA : MeasurableSet A) (h : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) :
    μ.real A = 1 / 2 ∧ (omega μ G A).toReal = 1 / 2 ∧ ∀ c < 1, ¬StrictTutte μ G c := by
  obtain ⟨h1, h2⟩ := two_sides hG hd hreg hA h
  have h3 : μ.real A = 1 / 2 := by
    have h4 : μ.real A = μ.real Aᶜ := by rw [measureReal_def, measureReal_def, ← h1]
    have := probReal_add_probReal_compl (μ := μ) hA
    linarith
  have h4 : (omega μ G A).toReal = 1 / 2 := by rw [h2]; exact h3
  refine ⟨h3, h4, fun c hc h5 => ?_⟩
  have := h5 A hA
  rw [h4, h3] at this
  linarith

end Paper10
