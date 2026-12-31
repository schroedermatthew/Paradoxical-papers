import Paper11.Circulation
import Paper11.ConullSet
import Paper11.LemmaOne
import Paper11.SwapSpace
import Paper3.InvProbFullSupp
import Paper3.Necessity

/-!
# Paper 11: what the probability forces (Section 2.2), and the necessary conditions

An invariant probability on the clopen sets extends to a unique Borel measure, and every color preserves it. Minimality gives full support. Each side has mass `1 / 2`, and a Borel cover
uses almost every copy. With full support a clopen cover is perfect. So the spectra satisfy the conditions of Theorem A.
-/

namespace Paper11

open Set Function MeasureTheory Paper3 Topology

variable {V I : Type} [TopologicalSpace V] (G : ColorGraph V I)

/-- **A colored graph as a system of named edges**: the names are the colors. -/
noncomputable def sysOf : Sys I V where
  act i := G.active i
  t i := restr (G.active i) (G.turn i)
  inv i := {
    invol := fun x => by
      by_cases h : x ∈ G.active i
      · rw [restr_of_mem h, restr_of_mem (G.stays i x h), G.invol]
      · rw [restr_of_notMem h, restr_of_notMem h]
    maps := fun x hx => by rw [restr_of_mem hx]; exact G.stays i x hx
    off := fun _ hx => restr_of_notMem hx }

theorem sysOf_t {i : I} {x : V} (h : x ∈ G.active i) : (sysOf G).t i x = G.turn i x := restr_of_mem h

theorem top_sysOf : (sysOf G).Top := ⟨G.active_clopen, fun i => continuous_restr (G.active_clopen i) (G.turn i).continuous⟩

variable {G}

/-- The mass of the clopen sets as a charge. -/
def chargeOf (ν : G.InvariantProb) : Charge V ℝ := ⟨ν.val, fun U W hU hW h => ν.add_disjoint U W hU hW h⟩

section Compact

variable [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]

/-- **The Borel extension** (Section 2.2). The probability on the clopen sets extends to exactly one Borel measure. It is a probability measure. -/
theorem exists_extension (ν : G.InvariantProb) : ∃! μ : Measure V, IsProbabilityMeasure μ ∧ ∀ U, IsClopen U → μ U = ENNReal.ofReal (ν.val U) := by
  obtain ⟨μ, hμ, h1⟩ := exists_measure (chargeOf ν) ν.nonneg
  refine ⟨μ, ⟨⟨?_⟩, h1⟩, fun μ' ⟨hμ', h2⟩ => (measure_ext_clopen fun U hU => by rw [h2 U hU]; exact (h1 U hU).symm)⟩
  rw [h1 univ isClopen_univ]
  change ENNReal.ofReal (ν.val univ) = 1
  rw [ν.univ_one, ENNReal.ofReal_one]

variable {ν : G.InvariantProb} {μ : Measure V} (hμ : ∀ U, IsClopen U → μ U = ENNReal.ofReal (ν.val U))
include hμ

/-- **Every color preserves the measure** of the Borel sets in its domain (Section 2.2). -/
theorem preserved_of_extension [IsFiniteMeasure μ] : Preserved (sysOf G) G.side μ where
  top := top_sysOf G
  side_lc := G.side_lc
  changes i x hx := by rw [sysOf_t G hx]; exact G.changes i x hx
  pres i := by
    have hcont := (top_sysOf G).cont i
    have hact := G.active_clopen i
    refine ⟨hcont.measurable, map_eq_of_clopen hcont fun U hU => ?_⟩
    change (μ.restrict (G.active i)) _ = (μ.restrict (G.active i)) U
    rw [Measure.restrict_apply (hU.preimage hcont).1.measurableSet, Measure.restrict_apply hU.1.measurableSet]
    have h1 : (sysOf G).t i ⁻¹' U ∩ G.active i = G.turn i '' (U ∩ G.active i) := by
      ext x
      constructor
      · rintro ⟨h1, h2⟩
        have h3 : G.turn i x ∈ U := by rw [← sysOf_t G h2]; exact h1
        exact ⟨G.turn i x, ⟨h3, G.stays i x h2⟩, G.invol i x⟩
      · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
        have h3 := G.stays i y h2
        refine ⟨?_, h3⟩
        change (sysOf G).t i (G.turn i y) ∈ U
        rw [sysOf_t G h3, G.invol]; exact h1
    have h2 := hU.inter hact
    rw [h1, hμ _ ⟨(G.turn i).isClosedMap _ h2.1, (G.turn i).isOpenMap _ h2.2⟩, hμ _ h2, ν.inv_active i h2 inter_subset_right]

/-- The image of a Borel subset of the domain of a color has the same measure. -/
theorem measure_turn [IsFiniteMeasure μ] (i : I) {A : Set V} (hA : MeasurableSet A) (hs : A ⊆ G.active i) : μ (G.turn i '' A) = μ A := by
  have h1 := ((preserved_of_extension hμ).map_t i).measure_preimage hA.nullMeasurableSet
  rw [← h1]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change (sysOf G).t i (G.turn i y) ∈ A
    rw [sysOf_t G (G.stays i y (hs hy)), G.invol]; exact hy
  · intro hx
    have h2 : (sysOf G).t i x ∈ A := hx
    have h3 : x ∈ G.active i := by
      by_contra h4
      rw [show (sysOf G).t i x = x from restr_of_notMem h4] at h2
      exact h4 (hs h2)
    rw [sysOf_t G h3] at h2
    exact ⟨_, h2, G.invol i x⟩

variable [Fintype I] {d : ℕ}

/-- **Each side has mass `1 / 2`** (Section 2.2). -/
theorem measure_side [IsProbabilityMeasure μ] (hreg : G.Regular d) (hd : 0 < d) (s : Bool) : μ.real (G.sideSet s) = 1 / 2 := by
  classical
  have h1 : μ.real (G.sideSet false) = μ.real (G.sideSet true) := (preserved_of_extension hμ).measure_sides hd fun x => by
    rw [← hreg x]; congr
  have h3 : G.sideSet false ∪ G.sideSet true = univ := eq_univ_of_forall fun x => by cases h : G.side x; exacts [Or.inl h, Or.inr h]
  have h2 : μ.real (G.sideSet false) + μ.real (G.sideSet true) = 1 := by
    have h4 := measureReal_union (μ := μ) (s₁ := G.sideSet false) (s₂ := G.sideSet true) (G.sideSet_disjoint false) (G.isClopen_sideSet true).1.measurableSet
    rw [h3, probReal_univ] at h4
    exact h4.symm
  cases s <;> linarith

/-- **A Borel cover uses almost every copy** (Section 2.2): the unused target mass is zero. -/
theorem ae_used [IsFiniteMeasure μ] (hreg : G.Regular d) (hd : 0 < d) {s : Bool} {k : ℕ} {inst : ColorGraph.Inst V I k} (hc : G.CoversSide s k inst) (hb : IsBorelMap inst) :
    ∀ᵐ x ∂μ, ∀ r, inst x r ≠ none := by
  classical
  have h1 := G.loadOfInst_coversLoad hc
  let f : I → V → ℕ := fun i x => ColorGraph.loadOfInst inst x i
  have hf : Covers (sysOf G) G.side s k f := {
    off := fun i x hx => h1.off x i hx
    inv := fun i x hx => by change ColorGraph.loadOfInst inst ((sysOf G).t i x) i = _; rw [sysOf_t G hx]; exact h1.symm x i hx
    source := h1.source
    target := h1.target }
  have h2 : ∀ i, Measurable (f i) := fun i => isBorelMap_iff_measurable.1 ((ColorGraph.loadOfInst_borel hb).eval i)
  filter_upwards [(preserved_of_extension hμ).ae_total hd (fun x => by rw [← hreg x]; congr) hf h2] with x hx r hr
  have h3 : ∑ i, ColorGraph.loadOfInst inst x i = k := hx
  rw [ColorGraph.sum_loadOfInst] at h3
  have h4 : (Finset.univ.filter fun r : Fin k => (inst x r).isSome) ⊂ Finset.univ := by
    rw [Finset.ssubset_univ_iff]
    intro h5
    have h6 := Finset.mem_univ r
    rw [← h5, Finset.mem_filter, hr] at h6
    exact Bool.noConfusion h6.2
  have h5 := Finset.card_lt_card h4
  rw [Finset.card_univ, Fintype.card_fin] at h5
  omega

omit hμ [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V] [Fintype I] in
/-- **Minimality gives full support** (Section 2.2). The support is a nonempty closed union of components. -/
theorem full_support_of_minimal (hmin : G.Minimal) (ν : G.InvariantProb) : ∀ U, IsClopen U → U.Nonempty → 0 < ν.val U := by
  let A : Set V := {x | ∀ U, IsClopen U → x ∈ U → 0 < ν.val U}
  -- the support is closed
  have hA : IsClosed A := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨U, hU, hxU, h1⟩ : ∃ U, IsClopen U ∧ x ∈ U ∧ ¬ 0 < ν.val U := by
      by_contra h; push Not at h
      exact hx fun U hU hxU => h U hU hxU
    exact Filter.mem_of_superset (hU.2.mem_nhds hxU) fun y hy h2 => h1 (h2 U hU hy)
  -- the support is nonempty
  have hne : A.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have h1 : ∀ x : V, ∃ U, IsClopen U ∧ x ∈ U ∧ ν.val U = 0 := fun x => by
      have h2 : x ∉ A := by rw [h]; exact notMem_empty x
      by_contra h3; push Not at h3
      exact h2 fun U hU hxU => lt_of_le_of_ne (ν.nonneg U hU) (h3 U hU hxU).symm
    choose U hU hxU hz using h1
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U (fun x => (hU x).2) fun x _ => mem_iUnion.2 ⟨x, hxU x⟩
    have h2 : ∀ s : Finset V, ν.val (⋃ x ∈ s, U x) = 0 := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using ν.val_empty
      | insert a s _ ih =>
        have hc : IsClopen (⋃ x ∈ s, U x) := s.finite_toSet.isClopen_biUnion fun x _ => hU x
        rw [Finset.set_biUnion_insert]
        have h3 := ν.add_disjoint (U a) ((⋃ x ∈ s, U x) \ U a) (hU a) (hc.diff (hU a)) disjoint_sdiff_right
        rw [union_sdiff_self] at h3
        have h4 := ν.val_mono (hc.diff (hU a)) hc sdiff_subset
        have h5 := ν.nonneg _ (hc.diff (hU a))
        rw [h3, hz a]; linarith
    have h3 := h2 s
    rw [univ_subset_iff.1 hs, ν.univ_one] at h3
    exact one_ne_zero h3
  -- the support is a union of components
  have hinv : ∀ i, ∀ x ∈ G.active i, x ∈ A → G.turn i x ∈ A := fun i x hx hxA U hU hxU => by
    have h1 := hU.inter (G.active_clopen i)
    have h2 : IsClopen (G.turn i '' (U ∩ G.active i)) := ⟨(G.turn i).isClosedMap _ h1.1, (G.turn i).isOpenMap _ h1.2⟩
    have h3 := hxA _ h2 ⟨G.turn i x, ⟨hxU, G.stays i x hx⟩, G.invol i x⟩
    rw [ν.inv_active i h1 inter_subset_right] at h3
    exact h3.trans_le (ν.val_mono h1 hU inter_subset_left)
  obtain ⟨x, hx⟩ := hne
  have hcomp : {y | G.toSimpleGraph.Reachable x y} ⊆ A := fun y hy => by
    obtain ⟨w⟩ := hy
    induction w with
    | nil => exact hx
    | cons hadj _ ih =>
      obtain ⟨i, hi, rfl⟩ := hadj
      exact ih (hinv i _ hi hx)
  have hall : A = univ := by
    have h1 := (hmin x).closure_eq
    exact univ_subset_iff.1 (h1 ▸ closure_minimal hcomp hA)
  exact fun U hU ⟨y, hy⟩ => (hall ▸ mem_univ y : y ∈ A) U hU hy

end Compact

/-! ### The necessary conditions -/

/-- **The spectra of the classification.** The clopen counts are `M` for both sides and for perfect matchings, the Borel counts of the sides are `T₀` and `T₁`, and the Borel perfect
counts are their intersection. -/
structure Spectra [Fintype I] [MeasurableSpace V] (G : ColorGraph V I) (M T₀ T₁ : AddSubmonoid ℕ) : Prop where
  clopenPerfect : G.clopenPerfect = M
  clopenSide : ∀ s, G.clopenSide s = M
  borelSide_zero : G.borelSide false = T₀
  borelSide_one : G.borelSide true = T₁
  borelPerfect : G.borelPerfect = (T₀ : Set ℕ) ∩ T₁

/-- **The necessary conditions** for a regular graph with an invariant probability of full support (Section 2). -/
theorem necessary [Fintype I] [MeasurableSpace V] [BorelSpace V] (G : ColorGraph V I) {d : ℕ} (hd : 0 < d) (hreg : G.Regular d) (hfull : G.HasFullSupportInvariantProb) :
    ∃ M T₀ T₁, Admissible d M T₀ T₁ ∧ Spectra G M T₀ T₁ := by
  have h1 := InvariantProb.clopenSide_eq_clopenPerfect_of_fullSupport hreg hd hfull
  refine ⟨G.clopenPerfectMonoid, G.borelSideMonoid false, G.borelSideMonoid true, ⟨G.degree_mem_clopenPerfect hreg, fun k hk => ?_, fun _ hk => G.borelSide_complement hreg hk,
    fun _ hk => G.borelSide_complement hreg hk⟩, ⟨rfl, fun s => ?_, rfl, rfl, G.borelPerfect_eq_inter⟩⟩
  · have h2 : k ∈ G.clopenPerfect := hk
    exact ⟨G.clopenSide_subset_borelSide false (G.clopenPerfect_subset_clopenSide false h2), G.clopenSide_subset_borelSide true (G.clopenPerfect_subset_clopenSide true h2)⟩
  · cases s
    · exact h1.1.symm
    · exact h1.2.symm

end Paper11
