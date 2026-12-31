import Paper10.Atomless
import Paper10.Factor
import Paper10.LemmaNine

/-!
# Paper 10: from a graph with two sides to the whole graph (proof of Proposition 10)

`A` is a Borel set, `𝒦` is a Borel set of odd components of `G - A`, and the Borel set `P` contains exactly one point of every member.
In the graph `pairGraph G A P 𝒦` a point `x` of `P` is joined to the points of `A` that have a neighbor in the member that contains
`x`. If all members satisfy (24), then `exists_assembled` turns a matching of this graph into a matching of `G`.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} {G : SimpleGraph X} {A P J V : Set X} {𝒦 : Set (Set X)}
  {φ : X → ℝ} {x y z : X}

/-- The point `z` of `A` has a neighbor in the member of `𝒦` that contains the point `x` of `P`. -/
def Link (G : SimpleGraph X) (A P : Set X) (𝒦 : Set (Set X)) (x z : X) : Prop := x ∈ P ∧ z ∈ A ∧ ∃ K ∈ 𝒦, x ∈ K ∧ ∃ y ∈ K, G.Adj y z

/-- The graph with the two sides `P` and `A`. -/
def pairGraph (G : SimpleGraph X) (A P : Set X) (𝒦 : Set (Set X)) : SimpleGraph X where
  Adj x z := x ≠ z ∧ (Link G A P 𝒦 x z ∨ Link G A P 𝒦 z x)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

section

variable [MeasurableEq X]

/-- The map that sends every point of a member of a Borel family to the representative of this member. -/
theorem MPRel.IsFam.exists_rep (h : R.IsFam 𝒦) (hP : MeasurableSet P) (hP1 : ∀ K ∈ 𝒦, ∃! x, x ∈ K ∧ x ∈ P) :
    ∃ ρ : X → X, Measurable ρ ∧ (∀ K ∈ 𝒦, ∀ y ∈ K, ρ y ∈ K ∧ ρ y ∈ P) ∧ ∀ y ∉ ⋃₀ 𝒦, ρ y = y := by
  classical
  have h1 : ∀ y, ∃ x, (y ∈ ⋃₀ 𝒦 → (∃ K ∈ 𝒦, y ∈ K ∧ x ∈ K) ∧ x ∈ P) ∧ (y ∉ ⋃₀ 𝒦 → x = y) := by
    intro y
    by_cases hy : y ∈ ⋃₀ 𝒦
    · obtain ⟨K, hK, hyK⟩ := hy
      obtain ⟨x, hx, -⟩ := hP1 K hK
      exact ⟨x, fun _ => ⟨⟨K, hK, hyK, hx.1⟩, hx.2⟩, fun h => absurd ⟨K, hK, hyK⟩ h⟩
    · exact ⟨y, fun h => absurd h hy, fun _ => rfl⟩
  choose ρ hρ1 hρ2 using h1
  have h2 : ∀ K ∈ 𝒦, ∀ y ∈ K, ρ y ∈ K ∧ ρ y ∈ P := by
    intro K hK y hy
    obtain ⟨⟨L, hL, h3, h4⟩, h5⟩ := hρ1 y ⟨K, hK, hy⟩
    obtain rfl := h.eq_of_mem hK hL hy h3
    exact ⟨h4, h5⟩
  refine ⟨ρ, R.measurable_of_graph (fun y => ?_) ?_, h2, hρ2⟩
  · by_cases hy : y ∈ ⋃₀ 𝒦
    · obtain ⟨K, hK, hyK⟩ := hy
      exact h.rel K hK y hyK _ (h2 K hK y hyK).1
    · rw [hρ2 y hy]; exact R.refl y
  · have h3 : (fun q : X × X => ρ q.1 = q.2) =
        fun q => (q.1 ∈ ⋃₀ 𝒦 ∧ (∃ K ∈ 𝒦, q.1 ∈ K ∧ q.2 ∈ K) ∧ q.2 ∈ P) ∨ (q.1 ∉ ⋃₀ 𝒦 ∧ q.1 = q.2) := by
      funext ⟨y, x⟩
      refine propext ?_
      by_cases hy : y ∈ ⋃₀ 𝒦
      · simp only [hy, true_and, not_true, false_and, or_false]
        constructor
        · rintro rfl; exact hρ1 y hy
        · rintro ⟨⟨K, hK, h4, h5⟩, h6⟩
          exact (hP1 K hK).unique (h2 K hK y h4) ⟨h5, h6⟩
      · simp only [hy, false_and, not_false_iff, true_and, false_or, hρ2 y hy]
    rw [h3]
    exact ((h.measurableSet_sUnion.mem.comp measurable_fst).and (h.measurable.and (hP.mem.comp measurable_snd))).or
      ((h.measurableSet_sUnion.mem.comp measurable_fst).not.and (measurable_fst.eq measurable_snd))

/-- `pairGraph G A P 𝒦` is a locally finite Borel graph inside `R`. -/
theorem isGraph_pairGraph (hG : R.IsGraph G) (h : R.IsFam 𝒦) (hA : MeasurableSet A) (hP : MeasurableSet P)
    (hP1 : ∀ K ∈ 𝒦, ∃! x, x ∈ K ∧ x ∈ P) : R.IsGraph (pairGraph G A P 𝒦) := by
  have hlink : Measurable fun q : X × X => Link G A P 𝒦 q.1 q.2 := by
    have h1 : (fun q : X × X => Link G A P 𝒦 q.1 q.2) =
        fun q => q.1 ∈ P ∧ q.2 ∈ A ∧ ∃ y, R.r q.1 y ∧ ((∃ K ∈ 𝒦, q.1 ∈ K ∧ y ∈ K) ∧ G.Adj y q.2) := by
      funext ⟨x, z⟩
      refine propext (and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩)
      · rintro ⟨K, hK, hx, y, hy, e⟩; exact ⟨y, h.rel K hK x hx y hy, ⟨K, hK, hx, hy⟩, e⟩
      · rintro ⟨y, -, ⟨K, hK, hx, hy⟩, e⟩; exact ⟨K, hK, hx, y, hy, e⟩
    rw [h1]
    refine (hP.mem.comp measurable_fst).and ((hA.mem.comp measurable_snd).and ?_)
    refine R.measurable_exists (Q := fun (q : X × X) y => (∃ K ∈ 𝒦, q.1 ∈ K ∧ y ∈ K) ∧ G.Adj y q.2) measurable_fst ?_
    exact (h.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).and
      (hG.measurable.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have hrel : ∀ {x z}, Link G A P 𝒦 x z → R.r x z := fun ⟨_, _, K, hK, hx, y, hy, e⟩ => R.trans (h.rel K hK _ hx y hy) (hG.rel e)
  refine ⟨(measurable_fst.eq measurable_snd).not.and (hlink.or (hlink.comp _root_.measurable_swap)),
    fun e => e.2.elim hrel fun h => R.symm (hrel h), fun x => ?_⟩
  -- finitely many neighbors
  have h1 : {z | Link G A P 𝒦 x z}.Finite := by
    by_cases hx : x ∈ ⋃₀ 𝒦
    · obtain ⟨K, hK, hxK⟩ := hx
      refine ((h.finite K hK).biUnion fun y _ => hG.finite y).subset ?_
      rintro z ⟨-, -, L, hL, hxL, y, hy, e⟩
      obtain rfl := h.eq_of_mem hK hL hxK hxL
      exact mem_biUnion hy e
    · refine finite_empty.subset ?_
      rintro z ⟨-, -, L, hL, hxL, -⟩
      exact hx ⟨L, hL, hxL⟩
  have h2 : {z | Link G A P 𝒦 z x}.Finite := by
    obtain ⟨ρ, -, hρ, -⟩ := h.exists_rep hP hP1
    refine ((hG.finite x).image ρ).subset ?_
    rintro z ⟨hzP, -, L, hL, hzL, y, hy, e⟩
    exact ⟨y, e.symm, (hP1 L hL).unique (hρ L hL y hy) ⟨hzL, hzP⟩⟩
  exact (h1.union h2).subset fun z hz => hz.2

end

/-- Every edge of `pairGraph` joins `P` to `A`. -/
theorem twoSided_pairGraph : TwoSided (pairGraph G A P 𝒦) P A := fun _ _ h => h.2.elim (fun h => .inl ⟨h.1, h.2.1⟩) fun h => .inr ⟨h.2.1, h.1⟩

theorem disjoint_of_subset (h𝒦 : 𝒦 ⊆ oddComps G A) (hP : P ⊆ ⋃₀ 𝒦) : Disjoint P A :=
  Set.disjoint_left.2 fun x hx hxA => by
    obtain ⟨K, hK, hxK⟩ := hP hx
    exact (mem_oddComps_iff (h𝒦 hK) hxK).1 hxA

/-- The members of `𝒦` with a point in `J`. -/
def meeting (𝒦 : Set (Set X)) (J : Set X) : Set (Set X) := {K | K ∈ 𝒦 ∧ (K ∩ J).Nonempty}

theorem meeting_subset : meeting 𝒦 J ⊆ 𝒦 := fun _ h => h.1

/-- The members with a point in `J ⊆ P` are also components of `G - N(J)`, where `N(J)` is the set of neighbors of `J` in
`pairGraph`. -/
theorem meeting_subset_oddComps (h𝒦 : 𝒦 ⊆ oddComps G A) (hP : P ⊆ ⋃₀ 𝒦) (hJ : J ⊆ P) :
    meeting 𝒦 J ⊆ oddComps G (nbrs (pairGraph G A P 𝒦) J) := by
  have hPA := disjoint_of_subset h𝒦 hP
  have hNA : nbrs (pairGraph G A P 𝒦) J ⊆ A := nbrs_subset twoSided_pairGraph hPA hJ
  rintro K ⟨hK, x, hxK, hxJ⟩
  obtain ⟨hxA, hKx⟩ := mem_oddComps_iff (h𝒦 hK) hxK
  obtain ⟨-, -, -, hfin, hodd⟩ := h𝒦 hK
  refine ⟨x, fun h => hxA (hNA h), Subset.antisymm ?_ ?_, hfin, hodd⟩
  · conv_lhs => rw [hKx]
    exact comp_subset_comp hNA x
  · -- all neighbors outside `K` belong to `N(J)`
    refine comp_subset_of_closed hxK fun y hy z e hz => ?_
    have h1 : z ∈ A ∨ z ∈ comp G A x := adj_comp hxA (hKx ▸ hy) e
    rcases h1 with h1 | h1
    · refine absurd ⟨x, hxJ, ?_, .inl ⟨hJ hxJ, h1, K, hK, hxK, y, hy, e⟩⟩ hz
      rintro rfl; exact hxA h1
    · rw [hKx]; exact h1

section

variable [MeasurableEq X]

theorem sUnion_meeting (h : R.IsFam 𝒦) (hJ : MeasurableSet J) : MeasurableSet (⋃₀ meeting 𝒦 J) := by
  have h1 : ⋃₀ meeting 𝒦 J = {x | ∃ y, R.r x y ∧ ((∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K) ∧ y ∈ J)} := by
    ext x
    constructor
    · rintro ⟨K, ⟨hK, y, hyK, hyJ⟩, hx⟩; exact ⟨y, h.rel K hK x hx y hyK, ⟨K, hK, hx, hyK⟩, hyJ⟩
    · rintro ⟨y, -, ⟨K, hK, hx, hyK⟩, hyJ⟩; exact ⟨K, ⟨hK, y, hyK, hyJ⟩, hx⟩
  rw [h1]
  exact (R.measurable_exists (Q := fun x y => (∃ K ∈ 𝒦, x ∈ K ∧ y ∈ K) ∧ y ∈ J) measurable_id
    (h.measurable.and (hJ.mem.comp measurable_snd))).setOf

/-- Condition (3) for the set `N(J)` and the members with a point in `J`. The number of these members is `μ(J)`. -/
theorem gap_of_meeting [IsProbabilityMeasure μ] (hG : R.IsGraph G) (hA : MeasurableSet A) (h : R.IsFam 𝒦) (h𝒦 : 𝒦 ⊆ oddComps G A)
    (hP : P ⊆ ⋃₀ 𝒦) (hPm : MeasurableSet P) (hP1 : ∀ K ∈ 𝒦, ∃! x, x ∈ K ∧ x ∈ P) {η : ℝ} (hη : 0 ≤ η) (hgap : TutteGap μ G η)
    (hJ : J ⊆ P) (hJm : MeasurableSet J) :
    μ.real J + η * (μ.real J * (μ.real P - μ.real J)) ≤ μ.real (nbrs (pairGraph G A P 𝒦) J) := by
  have hH := isGraph_pairGraph hG h hA hPm hP1
  set N := nbrs (pairGraph G A P 𝒦) J with hN
  have hNm : MeasurableSet N := measurableSet_nbrs hH hJm
  have hPA := disjoint_of_subset h𝒦 hP
  have hNA : N ⊆ A := nbrs_subset twoSided_pairGraph hPA hJ
  have h1 := meeting_subset_oddComps (P := P) h𝒦 hP hJ
  have h2 := sUnion_meeting h hJm
  have h3 := hgap N hNm (meeting 𝒦 J) h1 h2
  have hfam : R.IsFam (meeting 𝒦 J) := isFam_of_subset hG hNm (h1.trans oddComps_subset) h2
  have hJs : J ⊆ ⋃₀ meeting 𝒦 J := fun x hx => by
    obtain ⟨K, hK, hxK⟩ := hP (hJ hx)
    exact ⟨K, ⟨hK, x, hxK, hx⟩, hxK⟩
  have h4 : count μ (meeting 𝒦 J) = μ J := hfam.count_eq_measure hJm hJs fun K hK => by
    obtain ⟨x, hxK, hxJ⟩ := hK.2
    exact ⟨x, ⟨hxK, hxJ⟩, fun y hy => (hP1 K hK.1).unique ⟨hy.1, hJ hy.2⟩ ⟨hxK, hJ hxJ⟩⟩
  rw [h4] at h3
  -- the set `R` contains `P \ J`, and its complement contains `J`
  have h5 : P \ J ⊆ (N ∪ ⋃₀ meeting 𝒦 J)ᶜ := by
    rintro x ⟨hxP, hxJ⟩ (hx | ⟨K, ⟨hK, y, hyK, hyJ⟩, hxK⟩)
    · exact Set.disjoint_left.1 hPA hxP (hNA hx)
    · exact hxJ ((hP1 K hK).unique ⟨hxK, hxP⟩ ⟨hyK, hJ hyJ⟩ ▸ hyJ)
  have h6 : μ.real P - μ.real J ≤ μ.real (N ∪ ⋃₀ meeting 𝒦 J)ᶜ := by
    rw [← measureReal_sdiff hJ hJm]; exact measureReal_mono h5
  have h7 : μ.real J ≤ μ.real (N ∪ ⋃₀ meeting 𝒦 J) := measureReal_mono (hJs.trans subset_union_right)
  have h8 : μ.real J * (μ.real P - μ.real J) ≤ μ.real (N ∪ ⋃₀ meeting 𝒦 J)ᶜ * μ.real (N ∪ ⋃₀ meeting 𝒦 J) := by
    rw [mul_comm (μ.real (N ∪ ⋃₀ meeting 𝒦 J)ᶜ)]
    exact mul_le_mul h7 h6 (sub_nonneg.2 (measureReal_mono hJ)) measureReal_nonneg
  have h9 := mul_le_mul_of_nonneg_left h8 hη
  change μ.real J ≤ _ at h3
  linarith

end

end Paper10
