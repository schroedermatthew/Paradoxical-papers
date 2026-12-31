import Paper10.NullSets

/-!
# Paper 10: measurable sets and Borel sets (Section 1.1)

The hypotheses (1), (2) and (3) are stated in Lean for Borel sets. The paper states them for all sets that are measurable for the completion of
`μ`. Both versions say the same (`expands_iff`, `strictTutte_iff`, `tutteGap_iff`). A measurable set agrees with a Borel set outside a null
set, and we enlarge this null set to a union of classes (`exists_borel`). Outside it the components do not change, and so all numbers in these
conditions remain the same. In the same way a measurable matching agrees almost everywhere with a Borel matching (`exists_borel_matching`).
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} {G : SimpleGraph X} {A A' B B' Z : Set X} {𝒦 : Set (Set X)}

/-- A measurable set agrees with a Borel set outside an invariant Borel null set. -/
theorem MPRel.exists_borel [MeasurableEq X] (R : MPRel μ) (hA : NullMeasurableSet A μ) : ∃ A' Z, MeasurableSet A' ∧ MeasurableSet Z ∧ μ Z = 0 ∧
    (∀ x y, R.r x y → x ∈ Z → y ∈ Z) ∧ ∀ x ∉ Z, (x ∈ A ↔ x ∈ A') := by
  obtain ⟨A₀, hA₀, h1⟩ := hA
  obtain ⟨Z, hZ, hZ0, hZs, h2⟩ := R.exists_null h1
  exact ⟨A₀, Z, hA₀, hZ, hZ0, hZs, fun x hx => h2 x hx⟩

/-- The number that a point contributes to the count of a set of odd components. -/
theorem tsum_oddComps (h𝒦 : 𝒦 ⊆ oddComps G A) (x : X) : ∑' K : 𝒦, (K : Set X).indicator (fun _ => ((K : Set X).encard : ℝ≥0∞)⁻¹) x =
    (⋃₀ 𝒦).indicator (fun x => ((comp G A x).encard : ℝ≥0∞)⁻¹) x := by
  by_cases hx : x ∈ ⋃₀ 𝒦
  · obtain ⟨K, hK, hxK⟩ := hx
    rw [indicator_of_mem (mem_sUnion_of_mem hxK hK), tsum_eq_single ⟨K, hK⟩, indicator_of_mem hxK]
    · rw [← (mem_oddComps_iff (h𝒦 hK) hxK).2]
    · refine fun L hL => indicator_of_notMem (fun hxL => hL (Subtype.ext ?_)) _
      rw [(mem_oddComps_iff (h𝒦 L.2) hxL).2, ← (mem_oddComps_iff (h𝒦 hK) hxK).2]
  · rw [indicator_of_notMem hx, tsum_eq_zero_iff]
    exact fun K => indicator_of_notMem (fun hxK => hx ⟨K, K.2, hxK⟩) _

section

variable (hG : R.IsGraph G) (hZ : ∀ x y, R.r x y → x ∈ Z → y ∈ Z)
include hG hZ

/-- Outside an invariant set the components of `G - A` depend only on the part of `A` outside this set. -/
theorem comp_congr_off (h : ∀ x ∉ Z, (x ∈ A ↔ x ∈ A')) {x : X} (hx : x ∉ Z) : comp G A x = comp G A' x := by
  rw [← comp_del hG hZ hx, ← comp_del (A := A') hG hZ hx, comp, comp]
  have h1 : del (del G Z) A = del (del G Z) A' := by
    ext a b
    change (G.Adj a b ∧ a ∉ Z ∧ b ∉ Z) ∧ a ∉ A ∧ b ∉ A ↔ (G.Adj a b ∧ a ∉ Z ∧ b ∉ Z) ∧ a ∉ A' ∧ b ∉ A'
    exact and_congr_right fun h2 => and_congr (h a h2.2.1).not (h b h2.2.2).not
  rw [h1]

/-- A component that meets `Z` is contained in `Z`. -/
theorem subset_of_meets {x : X} (hx : x ∈ Z) : comp G A x ⊆ Z :=
  comp_subset_of_closed hx fun _ hy _ e _ => hZ _ _ (hG.rel e) hy

variable (hZ0 : μ Z = 0)
include hZ0

theorem cut_congr_off (h : ∀ x ∉ Z, (x ∈ A ↔ x ∈ A')) (h' : ∀ x ∉ Z, (x ∈ B ↔ x ∈ B')) : cut μ G A B = cut μ G A' B' := by
  have hae := measure_eq_zero_iff_ae_notMem.1 hZ0
  have h1 : (A : Set X) =ᵐ[μ] A' := by filter_upwards [hae] with x hx using h x hx
  rw [cut, setLIntegral_congr h1]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hae] with x hx
  have h2 : G.neighborSet x ∩ B = G.neighborSet x ∩ B' := by
    ext y
    exact and_congr_right fun e => h' y fun hy => hx (hZ _ _ (R.symm (hG.rel e)) hy)
  rw [h2]

theorem omega_congr_off (h : ∀ x ∉ Z, (x ∈ A ↔ x ∈ A')) : omega μ G A = omega μ G A' := by
  refine lintegral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ0] with x hx
  rw [tsum_oddComps subset_rfl, tsum_oddComps subset_rfl]
  have h1 := comp_congr_off hG hZ h hx
  have h2 : x ∈ ⋃₀ oddComps G A ↔ x ∈ ⋃₀ oddComps G A' := by
    rw [sUnion_oddComps, sUnion_oddComps]
    change (x ∉ A ∧ (comp G A x).Finite ∧ Odd (comp G A x).ncard) ↔ x ∉ A' ∧ (comp G A' x).Finite ∧ Odd (comp G A' x).ncard
    rw [h1, h x hx]
  by_cases h3 : x ∈ ⋃₀ oddComps G A
  · rw [indicator_of_mem h3, indicator_of_mem (h2.1 h3), h1]
  · rw [indicator_of_notMem h3, indicator_of_notMem fun h4 => h3 (h2.2 h4)]

end

variable [MeasurableEq X]

/-- **Condition (1)** holds for all Borel sets if and only if it holds for all measurable sets. -/
theorem expands_iff (hG : R.IsGraph G) {c₀ : ℝ} :
    Expands μ G c₀ ↔ ∀ A, NullMeasurableSet A μ → ENNReal.ofReal c₀ * μ A * μ Aᶜ ≤ cut μ G A Aᶜ := by
  refine ⟨fun h A hA => ?_, fun h A hA => h A hA.nullMeasurableSet⟩
  obtain ⟨A', Z, hA', hZ, hZ0, hZs, h1⟩ := R.exists_borel hA
  have h2 : (A : Set X) =ᵐ[μ] A' := by filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ0] with x hx using h1 x hx
  have h3 : (Aᶜ : Set X) =ᵐ[μ] (A'ᶜ : Set X) := by filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ0] with x hx using (h1 x hx).not
  rw [measure_congr h2, measure_congr h3, cut_congr_off (B' := A'ᶜ) hG hZs hZ0 h1 fun x hx => (h1 x hx).not]
  exact h A' hA'

/-- **Condition (2)** holds for all Borel sets if and only if it holds for all measurable sets. -/
theorem strictTutte_iff (hG : R.IsGraph G) {c : ℝ} :
    StrictTutte μ G c ↔ ∀ A, NullMeasurableSet A μ → (omega μ G A).toReal ≤ c * μ.real A := by
  refine ⟨fun h A hA => ?_, fun h A hA => h A hA.nullMeasurableSet⟩
  obtain ⟨A', Z, hA', hZ, hZ0, hZs, h1⟩ := R.exists_borel hA
  have h2 : (A : Set X) =ᵐ[μ] A' := by filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ0] with x hx using h1 x hx
  rw [measureReal_congr h2, omega_congr_off hG hZs hZ0 h1]
  exact h A' hA'

/-- **Condition (3)** holds for all Borel sets and all Borel sets of components if and only if it holds for all measurable ones. -/
theorem tutteGap_iff (hG : R.IsGraph G) {η : ℝ} :
    TutteGap μ G η ↔ ∀ A, NullMeasurableSet A μ → ∀ 𝒦 ⊆ oddComps G A, NullMeasurableSet (⋃₀ 𝒦) μ →
      (count μ 𝒦).toReal ≤ μ.real A - η * μ.real (A ∪ ⋃₀ 𝒦)ᶜ * μ.real (A ∪ ⋃₀ 𝒦) := by
  refine ⟨fun h A hA 𝒦 h𝒦 hO => ?_, fun h A hA 𝒦 h𝒦 hO => h A hA.nullMeasurableSet 𝒦 h𝒦 hO.nullMeasurableSet⟩
  obtain ⟨A', Z₁, hA', hZ₁, hZ₁0, hZ₁s, h1⟩ := R.exists_borel hA
  obtain ⟨O, Z₂, hO', hZ₂, hZ₂0, hZ₂s, h2⟩ := R.exists_borel hO
  -- one null set for both
  set Z := Z₁ ∪ Z₂ with hZdef
  have hZs : ∀ x y, R.r x y → x ∈ Z → y ∈ Z := fun x y hxy h => h.imp (hZ₁s x y hxy) (hZ₂s x y hxy)
  have hZ0 : μ Z = 0 := measure_union_null hZ₁0 hZ₂0
  have h1' : ∀ x ∉ Z, (x ∈ A ↔ x ∈ A') := fun x hx => h1 x fun h => hx (.inl h)
  have h2' : ∀ x ∉ Z, (x ∈ ⋃₀ 𝒦 ↔ x ∈ O) := fun x hx => h2 x fun h => hx (.inr h)
  -- the members that do not meet this set
  let 𝒦' : Set (Set X) := {K ∈ 𝒦 | ∃ x ∈ K, x ∉ Z}
  have h3 : ∀ x ∉ Z, (x ∈ ⋃₀ 𝒦 ↔ x ∈ ⋃₀ 𝒦') := fun x hx =>
    ⟨fun ⟨K, hK, hxK⟩ => ⟨K, ⟨hK, x, hxK, hx⟩, hxK⟩, fun ⟨K, hK, hxK⟩ => ⟨K, hK.1, hxK⟩⟩
  have h4 : ∀ x ∈ ⋃₀ 𝒦', x ∉ Z := by
    rintro x ⟨K, ⟨hK, y, hyK, hy⟩, hxK⟩ hx
    have h5 := subset_of_meets hG hZs (A := A) hx
    rw [← (mem_oddComps_iff (h𝒦 hK) hxK).2] at h5
    exact hy (h5 hyK)
  have h5 : 𝒦' ⊆ oddComps G A' := by
    rintro K ⟨hK, y, hyK, hy⟩
    obtain ⟨h6, h7⟩ := mem_oddComps_iff (h𝒦 hK) hyK
    obtain ⟨_, _, _, h8, h9⟩ := h𝒦 hK
    exact ⟨y, (h1' y hy).not.1 h6, h7.trans (comp_congr_off hG hZs h1' hy), h8, h9⟩
  have h6 : ⋃₀ 𝒦' = O \ Z := by
    ext x
    exact ⟨fun hx => ⟨(h2' x (h4 x hx)).1 ((h3 x (h4 x hx)).2 hx), h4 x hx⟩, fun hx => (h3 x hx.2).1 ((h2' x hx.2).2 hx.1)⟩
  have h7 := h A' hA' 𝒦' h5 (h6 ▸ hO'.diff (hZ₁.union hZ₂))
  have hae := measure_eq_zero_iff_ae_notMem.1 hZ0
  have h8 : count μ 𝒦 = count μ 𝒦' := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [tsum_oddComps h𝒦, tsum_oddComps h5]
    by_cases h9 : x ∈ ⋃₀ 𝒦
    · rw [indicator_of_mem h9, indicator_of_mem ((h3 x hx).1 h9), comp_congr_off hG hZs h1' hx]
    · rw [indicator_of_notMem h9, indicator_of_notMem fun h => h9 ((h3 x hx).2 h)]
  have h9 : (A : Set X) =ᵐ[μ] A' := by filter_upwards [hae] with x hx using h1' x hx
  have h10 : (A ∪ ⋃₀ 𝒦 : Set X) =ᵐ[μ] (A' ∪ ⋃₀ 𝒦' : Set X) := by
    filter_upwards [hae] with x hx using or_congr (h1' x hx) (h3 x hx)
  have h11 : ((A ∪ ⋃₀ 𝒦)ᶜ : Set X) =ᵐ[μ] ((A' ∪ ⋃₀ 𝒦')ᶜ : Set X) := by
    filter_upwards [hae] with x hx using (or_congr (h1' x hx) (h3 x hx)).not
  rw [h8, measureReal_congr h9, measureReal_congr h10, measureReal_congr h11]
  exact h7

/-- **Measurable matchings.** A matching whose partner map is measurable for the completion agrees almost everywhere with a Borel matching. -/
theorem exists_borel_matching (hG : R.IsGraph G) {m : X → X} (hm : IsMatching G m) (hmm : AEMeasurable m μ) :
    ∃ m', IsMatching G m' ∧ Measurable m' ∧ ∀ᵐ x ∂μ, m x = m' x := by
  obtain ⟨g, hg, h1⟩ := hmm
  obtain ⟨Z, hZ, hZ0, hZs, h2⟩ := R.exists_null h1
  have h3 : cutOff Z m = cutOff Z g := by
    funext x
    by_cases hx : x ∈ Z
    · rw [cutOff_of_mem hx, cutOff_of_mem hx]
    · rw [cutOff_of_notMem hx, cutOff_of_notMem hx, h2 x hx]
  refine ⟨cutOff Z m, ?_, h3 ▸ measurable_cutOff hZ hg, ?_⟩
  · have h4 := hm.cutOff hG hZs
    exact ⟨h4.invol, fun x hx => (h4.adj x hx).1⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ0] with x hx
    rw [cutOff_of_notMem hx]

end Paper10
