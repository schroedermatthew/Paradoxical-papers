import Paper11.Extension
import Paper11.LemmaThree

/-!
# Paper 11: a closed nowhere dense set of positive mass (Section 9.3)

We go through the nonempty clopen sets and take in each of them a clopen subset of small positive mass. The rest of a clopen set of positive mass is closed, contains no
nonempty open set, and still has positive mass.
-/

namespace Paper11

open Set MeasureTheory Topology Filter

/-- **A closed nowhere dense part of positive mass** of a nonempty clopen set. -/
theorem exists_thick {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {F Γ : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Archimedean F] [AddCommGroup Γ] {κ : Charge X (F × Γ)} (hf : FillsOn κ univ) {φ : F →+* ℝ}
    (hφ : StrictMono φ) (m : Measure X) [IsFiniteMeasure m] (hm : ∀ U, IsClopen U → m U = ENNReal.ofReal (φ (κ U).1)) {W : Set X} (hW : IsClopen W) (hne : W.Nonempty) :
    ∃ A ⊆ W, IsClosed A ∧ 0 < m A ∧ ∀ U, IsOpen U → U.Nonempty → ∃ V ⊆ U, IsClopen V ∧ V.Nonempty ∧ Disjoint V A := by
  classical
  have h1 : Countable (TopologicalSpace.Clopens X) := TopologicalSpace.Clopens.countable_iff_secondCountable.2 inferInstance
  let I := {U : TopologicalSpace.Clopens X // (U : Set X).Nonempty}
  have h2 : Countable I := inferInstance
  have hW0 : 0 < (κ W).1 := hf.pos W (subset_univ _) hW hne
  have hφ0 : 0 < φ (κ W).1 := by rw [← map_zero φ]; exact hφ hW0
  have hmW : 0 < m W := by rw [hm W hW, ENNReal.ofReal_pos]; exact hφ0
  obtain ⟨δ, hδ, hδs⟩ := ENNReal.exists_pos_sum_of_countable (ε := m W) hmW.ne' I
  -- small clopen sets
  have h3 : ∀ U : I, ∃ V ⊆ (U.1 : Set X), IsClopen V ∧ V.Nonempty ∧ m V ≤ δ U := fun U => by
    obtain ⟨x, hx⟩ := U.2
    obtain ⟨r, hr0, hr⟩ : ∃ r : ℚ, (0 : ℝ) < r ∧ (r : ℝ) < δ U := exists_rat_btwn (by exact_mod_cast hδ U)
    have hr' : (0 : F) < r := by exact_mod_cast hr0
    obtain ⟨V, hVU, hV, hxV, hVr⟩ := hf.exists_small (subset_univ _) U.1.2 hx hr'
    refine ⟨V, hVU, hV, ⟨x, hxV⟩, ?_⟩
    rw [hm V hV]
    refine ENNReal.ofReal_le_of_le_toReal ?_
    rw [ENNReal.coe_toReal]
    have h4 := (hφ hVr).le
    rw [map_ratCast] at h4
    exact h4.trans hr.le
  choose V hVU hV hVne hVm using h3
  refine ⟨W \ ⋃ U, V U, sdiff_subset, hW.1.sdiff (isOpen_iUnion fun U => (hV U).2), ?_, fun U hU hUne => ?_⟩
  · have h4 : m (⋃ U, V U) < m W := lt_of_le_of_lt ((measure_iUnion_le _).trans (tsum_le_tsum hVm)) hδs
    exact lt_of_lt_of_le (tsub_pos_of_lt h4) le_measure_sdiff
  · obtain ⟨x, hx⟩ := hUne
    obtain ⟨V', hV', hxV', hV'U⟩ := exists_isClopen_mem_of_isOpen hU hx
    refine ⟨V ⟨⟨V', hV'⟩, x, hxV'⟩, (hVU _).trans hV'U, hV _, hVne _, disjoint_left.2 fun y hy hy' => hy'.2 (mem_iUnion.2 ⟨_, hy⟩)⟩

end Paper11
