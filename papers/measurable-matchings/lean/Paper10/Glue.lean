import Paper10.Assemble

/-!
# Paper 10: a matching of the whole graph (proof of Proposition 10)

`exists_assembled` turns a matching between `P` and `A` into a matching of `G`: if it matches `x` in `P` with `z` in `A`, then `z` is
matched with a neighbor in the member that contains `x`, and the other points of this member are matched with one another. If `x` is
not covered, it remains uncovered, and the other points of the member are matched with one another.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} {G : SimpleGraph X} {A P V : Set X} {𝒦 : Set (Set X)}
  {φ : X → ℝ} {m : X → X} [MeasurableEq X]

/-- A Borel set `V` with exactly one point `v` in every member: if the representative `x ∈ P` of the member is matched with `z`, then
`v` is a neighbor of `z`, and otherwise `v = x`. -/
theorem exists_exits (hG : R.IsGraph G) (hφ : Injective φ) (hφm : Measurable φ) (h : R.IsFam 𝒦) (h𝒦 : 𝒦 ⊆ oddComps G A)
    (hP : P ⊆ ⋃₀ 𝒦) (hP1 : ∀ K ∈ 𝒦, ∃! x, x ∈ K ∧ x ∈ P) (hm : IsMatching (pairGraph G A P 𝒦) m) (hmm : Measurable m) {ρ : X → X}
    (hρm : Measurable ρ) (hρ : ∀ K ∈ 𝒦, ∀ y ∈ K, ρ y ∈ K ∧ ρ y ∈ P) :
    ∃ V, MeasurableSet V ∧ (∀ K ∈ 𝒦, ∃! v, v ∈ K ∧ v ∈ V) ∧ V ⊆ ⋃₀ 𝒦 ∧
      ∀ v ∈ V, (m (ρ v) ≠ ρ v → G.Adj v (m (ρ v))) ∧ (m (ρ v) = ρ v → v = ρ v) := by
  have hPA := disjoint_of_subset h𝒦 hP
  set W : Set X := {y | y ∈ ⋃₀ 𝒦 ∧ (m (ρ y) ≠ ρ y → G.Adj y (m (ρ y))) ∧ (m (ρ y) = ρ y → y = ρ y)} with hW
  have hWm : MeasurableSet W := by
    have h1 : Measurable fun y => m (ρ y) = ρ y := (hmm.comp hρm).eq hρm
    exact (h.measurableSet_sUnion.mem.and ((h1.not.imp (hG.measurable.comp (measurable_id.prodMk (hmm.comp hρm)))).and
      (h1.imp (measurable_id.eq hρm)))).setOf
  -- every member meets `W`
  have hne : ∀ K ∈ 𝒦, (K ∩ W).Nonempty := by
    intro K hK
    obtain ⟨x, ⟨hxK, hxP⟩, hx⟩ := hP1 K hK
    have hρx : ∀ y ∈ K, ρ y = x := fun y hy => hx _ (hρ K hK y hy)
    by_cases h1 : m x = x
    · exact ⟨x, hxK, ⟨K, hK, hxK⟩, fun h2 => absurd (by rw [hρx x hxK, h1]) h2, fun _ => (hρx x hxK).symm⟩
    · obtain ⟨-, h2 | h2⟩ := hm.adj x h1
      · obtain ⟨-, -, L, hL, hxL, y, hy, e⟩ := h2
        obtain rfl := h.eq_of_mem hK hL hxK hxL
        exact ⟨y, hy, ⟨K, hK, hy⟩, fun _ => by rw [hρx y hy]; exact e, fun h3 => absurd (by rw [hρx y hy] at h3; exact h3) h1⟩
      · exact absurd h2.2.1 (Set.disjoint_left.1 hPA hxP)
  let 𝒱 : Set (Set X) := {L | ∃ K ∈ 𝒦, L = K ∩ W}
  have h𝒱 : R.IsFam 𝒱 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨K, hK, rfl⟩; exact (h.finite K hK).subset inter_subset_left
    · rintro _ ⟨K, hK, rfl⟩; exact hne K hK
    · rintro _ ⟨K, hK, rfl⟩ _ ⟨L, hL, rfl⟩ hKL
      refine Set.disjoint_left.2 fun x hx hx' => hKL ?_
      rw [h.eq_of_mem hK hL hx.1 hx'.1]
    · rintro _ ⟨K, hK, rfl⟩ x hx y hy; exact h.rel K hK x hx.1 y hy.1
    · have h1 : (fun q : X × X => ∃ L ∈ 𝒱, q.1 ∈ L ∧ q.2 ∈ L) = fun q => (∃ K ∈ 𝒦, q.1 ∈ K ∧ q.2 ∈ K) ∧ q.1 ∈ W ∧ q.2 ∈ W := by
        funext ⟨x, y⟩
        refine propext ⟨?_, ?_⟩
        · rintro ⟨_, ⟨K, hK, rfl⟩, hx, hy⟩; exact ⟨⟨K, hK, hx.1, hy.1⟩, hx.2, hy.2⟩
        · rintro ⟨⟨K, hK, hx, hy⟩, hx', hy'⟩; exact ⟨_, ⟨K, hK, rfl⟩, ⟨hx, hx'⟩, ⟨hy, hy'⟩⟩
      rw [h1]
      exact h.measurable.and ((hWm.mem.comp measurable_fst).and (hWm.mem.comp measurable_snd))
  obtain ⟨V, hV1, hVm, hV2⟩ := h𝒱.exists_transversal hφ hφm
  have hVW : V ⊆ W := fun v hv => by
    obtain ⟨_, ⟨K, hK, rfl⟩, h1⟩ := hV1 hv
    exact h1.2
  refine ⟨V, hVm, fun K hK => ?_, fun v hv => (hVW hv).1, fun v hv => (hVW hv).2⟩
  obtain ⟨v, ⟨hvK, hvV⟩, hv⟩ := hV2 _ ⟨K, hK, rfl⟩
  exact ⟨v, ⟨hvK.1, hvV⟩, fun w hw => hv w ⟨⟨hw.1, hVW hw.2⟩, hw.2⟩⟩

/-- **From `P` and `A` to the whole graph.** The points of `A` that `m` covers are covered by `M`, and `M` misses no other points of the
members of `𝒦` than the points of `P` that `m` misses. -/
theorem exists_assembled (hG : R.IsGraph G) (hφ : Injective φ) (hφm : Measurable φ) (hA : MeasurableSet A) (h : R.IsFam 𝒦)
    (h𝒦 : 𝒦 ⊆ oddComps G A) (hcrit : ∀ K ∈ 𝒦, Critical G K) (hP : P ⊆ ⋃₀ 𝒦) (hPm : MeasurableSet P)
    (hP1 : ∀ K ∈ 𝒦, ∃! x, x ∈ K ∧ x ∈ P) (hm : IsMatching (pairGraph G A P 𝒦) m) (hmm : Measurable m) :
    ∃ M : X → X, IsMatching G M ∧ Measurable M ∧ (∀ z ∈ A, m z ≠ z → M z ≠ z) ∧ ∀ x ∈ ⋃₀ 𝒦, M x = x → x ∈ P ∧ m x = x := by
  classical
  have hPA := disjoint_of_subset h𝒦 hP
  have hUA : ∀ z ∈ A, z ∉ ⋃₀ 𝒦 := fun z hz ⟨K, hK, hzK⟩ => (mem_oddComps_iff (h𝒦 hK) hzK).1 hz
  obtain ⟨ρ, hρm, hρ, -⟩ := h.exists_rep hPm hP1
  obtain ⟨V, hVm, hV1, hVU, hV⟩ := exists_exits hG hφ hφm h h𝒦 hP hP1 hm hmm hρm hρ
  obtain ⟨m₁, hm₁, hm₁m, hin, -⟩ := h.exists_matching hG hφ hφm hVm hV1 hcrit
  obtain ⟨v, hvm, hv, -⟩ := h.exists_rep hVm hV1
  let M : X → X := fun y => if y ∈ ⋃₀ 𝒦 then (if y ∈ V then (if m (ρ y) = ρ y then y else m (ρ y)) else m₁ y) else
    if y ∈ A ∧ m y ≠ y then v (m y) else y
  -- the values of `M`
  have hMa : ∀ y ∈ ⋃₀ 𝒦, y ∉ V → M y = m₁ y := fun y hy hyV => by simp only [M, ite_eq_left hy, ite_eq_right hyV]
  have hMb : ∀ y ∈ V, m (ρ y) = ρ y → M y = y := fun y hy h1 => by simp only [M, ite_eq_left (hVU hy), ite_eq_left hy, ite_eq_left h1]
  have hMc : ∀ y ∈ V, m (ρ y) ≠ ρ y → M y = m (ρ y) := fun y hy h1 => by
    simp only [M, ite_eq_left (hVU hy), ite_eq_left hy, ite_eq_right h1]
  have hMd : ∀ y ∈ A, m y ≠ y → M y = v (m y) := fun y hy h1 => by
    simp only [M, ite_eq_right (hUA y hy), ite_eq_left (show y ∈ A ∧ m y ≠ y from ⟨hy, h1⟩)]
  have hMe : ∀ y ∉ ⋃₀ 𝒦, ¬(y ∈ A ∧ m y ≠ y) → M y = y := fun y hy h1 => by simp only [M, ite_eq_right hy, ite_eq_right h1]
  -- the point `v` of the member of a matched point of `P`
  have hpart : ∀ z ∈ A, m z ≠ z → v (m z) ∈ V ∧ ρ (v (m z)) = m z ∧ m (ρ (v (m z))) = z ∧ m (ρ (v (m z))) ≠ ρ (v (m z)) := by
    intro z hz h1
    have h2 : m z ∈ P := (twoSided_pairGraph).of_right hPA hz (hm.adj z h1)
    obtain ⟨K, hK, hzK⟩ := hP h2
    obtain ⟨h3, h4⟩ := hv K hK _ hzK
    have h5 : ρ (v (m z)) = m z := (hP1 K hK).unique (hρ K hK _ h3) ⟨hzK, h2⟩
    have h6 : m (ρ (v (m z))) = z := by rw [h5, hm.invol]
    exact ⟨h4, h5, h6, by rw [h6, h5]; exact h1.symm⟩
  have hback : ∀ y ∈ V, m (ρ y) ≠ ρ y → m (ρ y) ∈ A ∧ m (m (ρ y)) ≠ m (ρ y) ∧ v (m (m (ρ y))) = y := by
    intro y hy h1
    obtain ⟨K, hK, hyK⟩ := hVU hy
    obtain ⟨h2, h3⟩ := hρ K hK y hyK
    refine ⟨(twoSided_pairGraph).of_left hPA h3 (hm.adj _ h1), by rw [hm.invol]; exact h1.symm, ?_⟩
    rw [hm.invol]
    exact (hV1 K hK).unique (hv K hK _ h2) ⟨hyK, hy⟩
  have hMm : IsMatching G M := by
    constructor
    · intro y
      by_cases hy : y ∈ ⋃₀ 𝒦
      · by_cases hyV : y ∈ V
        · by_cases h1 : m (ρ y) = ρ y
          · rw [hMb y hyV h1, hMb y hyV h1]
          · obtain ⟨h2, h3, h4⟩ := hback y hyV h1
            rw [hMc y hyV h1, hMd _ h2 h3, h4]
        · obtain ⟨K, hK, hyK⟩ := hy
          obtain ⟨h1, -⟩ := hin K hK y ⟨hyK, hyV⟩
          rw [hMa y ⟨K, hK, hyK⟩ hyV, hMa _ ⟨K, hK, h1.1⟩ h1.2, hm₁.invol]
      · by_cases h1 : y ∈ A ∧ m y ≠ y
        · obtain ⟨h2, -, h4, h5⟩ := hpart y h1.1 h1.2
          rw [hMd y h1.1 h1.2, hMc _ h2 h5, h4]
        · rw [hMe y hy h1, hMe y hy h1]
    · intro y hne
      by_cases hy : y ∈ ⋃₀ 𝒦
      · by_cases hyV : y ∈ V
        · by_cases h1 : m (ρ y) = ρ y
          · exact absurd (hMb y hyV h1) hne
          · rw [hMc y hyV h1]; exact (hV y hyV).1 h1
        · obtain ⟨K, hK, hyK⟩ := hy
          rw [hMa y ⟨K, hK, hyK⟩ hyV]
          exact hm₁.adj y (hin K hK y ⟨hyK, hyV⟩).2
      · by_cases h1 : y ∈ A ∧ m y ≠ y
        · obtain ⟨h2, -, h4, h5⟩ := hpart y h1.1 h1.2
          rw [hMd y h1.1 h1.2]
          have h6 := (hV _ h2).1 h5
          rw [h4] at h6
          exact h6.symm
        · exact absurd (hMe y hy h1) hne
  refine ⟨M, hMm, ?_, ?_, ?_⟩
  · have h1 : MeasurableSet {y | m (ρ y) = ρ y} := ((hmm.comp hρm).eq hρm).setOf
    have h2 : MeasurableSet {y | y ∈ A ∧ m y ≠ y} := (hA.mem.and (hmm.eq measurable_id).not).setOf
    exact Measurable.ite h.measurableSet_sUnion (Measurable.ite hVm (Measurable.ite h1 measurable_id (hmm.comp hρm)) hm₁m)
      (Measurable.ite h2 (hvm.comp hmm) measurable_id)
  · intro z hz h1 h2
    obtain ⟨h3, -, -, -⟩ := hpart z hz h1
    rw [hMd z hz h1] at h2
    rw [h2] at h3
    exact hUA z hz (hVU h3)
  · intro x hx h1
    by_cases hxV : x ∈ V
    · by_cases h2 : m (ρ x) = ρ x
      · obtain ⟨K, hK, hxK⟩ := hx
        have h3 := (hV x hxV).2 h2
        rw [h3]
        exact ⟨(hρ K hK x hxK).2, h2⟩
      · rw [hMc x hxV h2] at h1
        exact absurd h1 ((hV x hxV).1 h2).ne'
    · obtain ⟨K, hK, hxK⟩ := hx
      rw [hMa x ⟨K, hK, hxK⟩ hxV] at h1
      exact absurd h1 (hin K hK x ⟨hxK, hxV⟩).2

end Paper10
