import Paper1.Measured
import Paper1.TupleForests

/-!
# Paper 1: Proposition 9.4, fixed domains and ranges

The three cases are `proposition94` for all tuples, `proposition94_forest` for the tuples that give a
forest without parallel edges, and `proposition94_noInvariant` for such tuples with no invariant Borel
probability. `proposition94_regular` is the remark at the end of Section 9.4.
-/

namespace Paper1

open Topology TopologicalSpace MeasureTheory

/-! ### Invariant probabilities of a tuple -/

/-- An action of the free product preserves a probability if the generators do. -/
theorem Act.map_eq_of_generators {I X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {α : Act (Flips I) X} {μ : Measure X} (h : ∀ i, μ.map (α.map (Flips.of i)) = μ)
    (g : Flips I) : μ.map (α.map g) = μ := by
  have hmeas : ∀ g, Measurable (α.map g) := fun g => (α.map g).continuous.measurable
  have hmul : ∀ g g', μ.map (α.map (g * g')) = (μ.map (α.map g')).map (α.map g) := by
    intro g g'
    have e : (α.map (g * g') : X → X) = α.map g ∘ α.map g' := funext (α.map_mul g g')
    rw [Measure.map_map (hmeas g) (hmeas g'), e]
  have hone : μ.map (α.map 1) = μ := by
    have e : (α.map 1 : X → X) = id := funext α.map_one
    rw [e, Measure.map_id]
  exact Flips.induction_on (p := fun g => μ.map (α.map g) = μ) g hone h
    fun g g' ih ih' => by rw [hmul, ih', ih]

namespace SideData

variable {I X : Type*} [TopologicalSpace X] (S : SideData I X)

section Invariant

variable [MeasurableSpace X]

/-- **Invariant Borel probabilities of a tuple** (Section 9.4): each `h i` preserves the probability on
every Borel subset of `D i`. -/
def HasInvariantProb (h : S.Tuples) : Prop :=
  ∃ μ : Measure X, IsProbabilityMeasure μ ∧
    ∀ i, ∀ E ⊆ S.D i, MeasurableSet E → μ (S.label h i '' E) = μ E

variable [BorelSpace X]

/-- **Invariance for the partial map is invariance for its involution**, by splitting a set among the
three clopen regions. -/
theorem invariant_iff (h : S.Tuples) (μ : Measure X) (i : I) :
    (∀ E ⊆ S.D i, MeasurableSet E → μ (S.label h i '' E) = μ E) ↔ μ.map (swap (h i)) = μ := by
  have hDR := S.disjoint_DR i
  have hT : Measurable (swap (h i)) :=
    (continuous_swap hDR (S.isClopen_D i) (S.isClopen_R i) (h i)).measurable
  have hD : MeasurableSet (S.D i) := (S.isClopen_D i).2.measurableSet
  have hR : MeasurableSet (S.R i) := (S.isClopen_R i).2.measurableSet
  have himg : ∀ E : Set X, swap (h i) '' E = swap (h i) ⁻¹' E := by
    intro E
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [Set.mem_preimage, swap_swap hDR]
      exact hy
    · exact fun hx => ⟨_, hx, swap_swap hDR _ x⟩
  have hD' : ∀ x, swap (h i) x ∈ S.D i ↔ x ∈ S.R i := by
    refine fun x => ⟨fun hx => ?_, swap_mem_left hDR _⟩
    have h1 := swap_mem_right (h i) hx
    rwa [swap_swap hDR] at h1
  constructor
  · intro hinv
    have hinv' : ∀ E ⊆ S.D i, MeasurableSet E → μ (swap (h i) ⁻¹' E) = μ E := by
      intro E h1 h2
      rw [← himg]
      exact hinv E h1 h2
    refine Measure.ext fun E hE => ?_
    rw [Measure.map_apply hT hE]
    have split : ∀ F : Set X, μ F =
        μ (F ∩ S.D i) + (μ (F \ S.D i ∩ S.R i) + μ ((F \ S.D i) \ S.R i)) := fun F => by
      rw [measure_inter_add_sdiff _ hR, measure_inter_add_sdiff _ hD]
    have h1 : μ (swap (h i) ⁻¹' E ∩ S.D i) = μ (E \ S.D i ∩ S.R i) := by
      rw [← hinv' _ Set.inter_subset_right ((hT hE).inter hD)]
      congr 1
      ext x
      rw [Set.mem_preimage, Set.mem_inter_iff, Set.mem_preimage, swap_swap hDR, hD']
      exact ⟨fun hx => ⟨⟨hx.1, Set.disjoint_right.1 hDR hx.2⟩, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩
    have h2 : μ (swap (h i) ⁻¹' E \ S.D i ∩ S.R i) = μ (E ∩ S.D i) := by
      rw [← hinv' _ Set.inter_subset_right (hE.inter hD)]
      congr 1
      ext x
      change ((swap (h i) x ∈ E ∧ x ∉ S.D i) ∧ x ∈ S.R i) ↔ (swap (h i) x ∈ E ∧ swap (h i) x ∈ S.D i)
      rw [hD']
      exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, Set.disjoint_right.1 hDR hx.2⟩, hx.2⟩⟩
    have h3 : (swap (h i) ⁻¹' E \ S.D i) \ S.R i = (E \ S.D i) \ S.R i := by
      ext x
      refine and_congr_left fun hxR => and_congr_left fun hxD => ?_
      rw [Set.mem_preimage, swap_outside _ hxD hxR]
    rw [split (swap (h i) ⁻¹' E), split E, h1, h2, h3, add_left_comm]
  · intro hmap E _ hE
    change μ (swap (h i) '' E) = μ E
    rw [himg, ← Measure.map_apply hT hE, hmap]

theorem hasInvariantProb_iff {h : S.Tuples} :
    S.HasInvariantProb h ↔ S.action h ∈ measuredActions (Flips I) X := by
  have e : ∀ i, ((S.action h).map (Flips.of i) : X → X) = swap (h i) := fun i =>
    funext (S.action_of h i)
  constructor
  · rintro ⟨μ, hμ, hinv⟩
    refine ⟨μ, hμ, Act.map_eq_of_generators fun i => ?_⟩
    rw [e]
    exact (S.invariant_iff h μ i).1 (hinv i)
  · rintro ⟨μ, hμ, hinv⟩
    refine ⟨μ, hμ, fun i => (S.invariant_iff h μ i).2 ?_⟩
    rw [← e]
    exact hinv _

/-- **To have no invariant probability is an open condition**, by compactness of the space of
probabilities. -/
theorem isOpen_noInvariantProb [Countable I] [CompactSpace X] [MetrizableSpace X] [ZeroDimensionalSpace X] :
    IsOpen {h : S.Tuples | ¬S.HasInvariantProb h} := by
  have h1 := (isClosed_measuredActions (Γ := Flips I) (X := X)).preimage
    S.isInducing_action.continuous
  have e : {h : S.Tuples | ¬S.HasInvariantProb h} =
      (S.action ⁻¹' measuredActions (Flips I) X)ᶜ := by
    ext h
    exact not_congr S.hasInvariantProb_iff
  rw [e]
  exact h1.isOpen_compl

/-- An invariant probability of an extension projects to an invariant probability. -/
theorem closedUnderExtensions_noInvariantProb :
    S.ClosedUnderExtensions {h | ¬S.HasInvariantProb h} := by
  rintro h hh h' q hq ⟨μ, hμ, hinv⟩
  have hqm := hq.continuous.measurable
  refine hh ⟨μ.map q, (Measure.isProbabilityMeasure_map_iff hqm.aemeasurable).2 hμ, fun i =>
    (S.invariant_iff h _ i).2 ?_⟩
  have hT : ∀ h : S.Tuples, Measurable (swap (h i)) := fun h =>
    (continuous_swap (S.disjoint_DR i) (S.isClopen_D i) (S.isClopen_R i) (h i)).measurable
  have e : swap (h i) ∘ q = q ∘ swap (h' i) := funext fun x => (hq.map_swap i x).symm
  rw [Measure.map_map (hT h) hqm, e, ← Measure.map_map hqm (hT h'),
    (S.invariant_iff h' μ i).1 (hinv i)]

end Invariant

/-! ### Hall's condition decides -/

/-- **The conclusions of Proposition 9.4 for one tuple.** Every clopen set of vertices that is covered by an
ordinary matching is covered by a clopen matching. In particular there is a clopen perfect matching of
`A ∪ B` exactly when Hall's ordinary condition holds on both sides, and there is a clopen matching that covers
one side exactly when the condition holds on this side. -/
structure MatchingsSuffice (h : S.Tuples) : Prop where
  covers : ∀ W : Set X, IsClopen W → (∃ W' m, W ⊆ W' ∧ IsMatchingOn (S.graph h) W' m) →
    ∃ P, IsMatchingCover (S.label h) W P
  both_sides : (∃ P, IsMatchingCover (S.label h) (S.A ∪ S.B) P) ↔
    Hall (S.graph h) S.A ∧ Hall (S.graph h) S.B
  side_A : (∃ P, IsMatchingCover (S.label h) S.A P) ↔ Hall (S.graph h) S.A
  side_B : (∃ P, IsMatchingCover (S.label h) S.B P) ↔ Hall (S.graph h) S.B

variable {S}

/-- The edges go between the two sides. -/
theorem graph_sides {h : S.Tuples} {x y : X} (hxy : (S.graph h).Adj x y) :
    x ∈ S.A ∧ y ∈ S.B ∨ x ∈ S.B ∧ y ∈ S.A := by
  obtain ⟨i, hx, rfl⟩ := graph_adj.1 hxy
  rcases hx with hD | hR
  · have h1 := swap_mem_right (h i) hD
    exact (S.opposite i).imp (fun h2 => ⟨h2.1 hD, h2.2 h1⟩) fun h2 => ⟨h2.1 hD, h2.2 h1⟩
  · have h1 := swap_mem_left (S.disjoint_DR i) (h i) hR
    exact (S.opposite i).symm.imp (fun h2 => ⟨h2.2 hR, h2.1 h1⟩) fun h2 => ⟨h2.2 hR, h2.1 h1⟩

theorem graph_side_A {h : S.Tuples} (x y : X) (hxy : (S.graph h).Adj x y) : x ∈ S.A ↔ y ∉ S.A := by
  rcases graph_sides hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact iff_of_true h1 (Set.disjoint_right.1 S.disjoint h2)
  · exact iff_of_false (Set.disjoint_right.1 S.disjoint h1) (not_not.2 h2)

theorem graph_side_B {h : S.Tuples} (x y : X) (hxy : (S.graph h).Adj x y) : x ∈ S.B ↔ y ∉ S.B := by
  rcases graph_sides hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact iff_of_false (Set.disjoint_left.1 S.disjoint h1) (not_not.2 h2)
  · exact iff_of_true h1 (Set.disjoint_left.1 S.disjoint h2)

/-- If ordinary matchings can be replaced by clopen matchings, then Hall's condition decides. -/
theorem matchingsSuffice_of [Finite I] {h : S.Tuples} (hh : ∀ W : Set X, IsClopen W →
    (∃ P, IsOrdinaryCover (S.label h) W P) → ∃ P, IsMatchingCover (S.label h) W P) :
    S.MatchingsSuffice h := by
  have hlf := labelGraph_finite (S.label h)
  have hne : ∀ i, ∀ x ∈ (S.label h i).source, S.label h i x ≠ x := fun i x hx =>
    Present.swap_ne (Or.inl hx)
  have hto : ∀ {W C : Set X}, C ⊆ W → (∃ P, IsMatchingCover (S.label h) W P) →
      Hall (S.graph h) C := by
    rintro W C hCW ⟨P, hP⟩
    obtain ⟨m, hm⟩ := hP.ordinary.exists_matching hne
    exact hm.hall (fun v hv => hP.cover v (hCW hv)) fun a _ => hlf a
  have hside : ∀ C : Set X, IsClopen C → (∀ x y, (S.graph h).Adj x y → (x ∈ C ↔ y ∉ C)) →
      Hall (S.graph h) C → ∃ P, IsMatchingCover (S.label h) C P := by
    intro C hC hbip hH
    obtain ⟨W, m, hCW, hm⟩ := exists_matching_of_hall (fun a _ => hlf a) hbip hH
    obtain ⟨P, hP⟩ := exists_cover_of_matching hm
    exact hh C hC ⟨P, hP.sub, hP.unique, fun v hv => hP.cover v (hCW hv)⟩
  refine ⟨?_, ⟨fun hP => ⟨hto Set.subset_union_left hP, hto Set.subset_union_right hP⟩, ?_⟩,
    ⟨hto subset_rfl, hside S.A S.isClopen_A graph_side_A⟩,
    ⟨hto subset_rfl, hside S.B S.isClopen_B graph_side_B⟩⟩
  · rintro W hW ⟨W', m, hWW, hm⟩
    obtain ⟨P, hP⟩ := exists_cover_of_matching hm
    exact hh W hW ⟨P, hP.sub, hP.unique, fun v hv => hP.cover v (hWW hv)⟩
  rintro ⟨hA, hB⟩
  have e : (S.A ∪ S.B) \ S.A = S.B := Set.union_sdiff_cancel_left S.disjoint.le_bot
  obtain ⟨m, hm⟩ := exists_matching_of_hall_both (G := S.graph h) (W := S.A ∪ S.B) (fun a _ => hlf a)
    (fun x y hxy => (graph_sides hxy).elim (fun h1 => Or.inr h1.2) fun h1 => Or.inl h1.2)
    Set.subset_union_left graph_side_A hA (by rw [e]; exact hB)
  exact hh _ (S.isClopen_A.union S.isClopen_B) (exists_cover_of_matching hm)

variable (S) [Finite I] [IsCantor X]

/-- The proposition for a subspace that is a `G_δ` and closed under extensions. -/
theorem exists_generic_hall {T : Set S.Tuples} (hG : IsGδ T) (hT : S.ClosedUnderExtensions T) :
    ∃ 𝒢 : Set T, IsGδ 𝒢 ∧ Dense 𝒢 ∧ ∀ h ∈ 𝒢, S.MatchingsSuffice (h : S.Tuples) := by
  obtain ⟨𝒢, h1, h2, h3⟩ := S.exists_generic_tuples hG hT
  exact ⟨𝒢, h1, h2, fun h hh => matchingsSuffice_of (h3 h hh)⟩

/-- **Proposition 9.4, for all tuples.** On a Cantor space `X` two clopen sides and finitely many pairs
`D i`, `R i` of clopen subsets of opposite sides are fixed. For the tuples of homeomorphisms
`h i : D i → R i` in a dense `G_δ`, every clopen set of vertices covered by an ordinary matching is covered by
a clopen matching. So Hall's ordinary condition decides whether there is a clopen perfect matching, and
whether there is a clopen matching that covers a given side. -/
theorem proposition94 :
    ∃ 𝒢 : Set S.Tuples, IsGδ 𝒢 ∧ Dense 𝒢 ∧ ∀ h ∈ 𝒢, S.MatchingsSuffice h := by
  obtain ⟨𝒢, h1, h2, h3⟩ := S.exists_generic_hall (T := Set.univ) IsGδ.univ fun _ _ _ _ _ => trivial
  let e := (Homeomorph.Set.univ S.Tuples).symm
  exact ⟨e ⁻¹' 𝒢, h1.preimage e.continuous, h2.preimage e.isOpenMap, fun h hh => h3 _ hh⟩

/-- **Proposition 9.4, relative to the tuples that give a forest without parallel edges.** -/
theorem proposition94_forest : ∃ 𝒢 : Set {h : S.Tuples | S.IsForest h}, IsGδ 𝒢 ∧ Dense 𝒢 ∧
    ∀ h ∈ 𝒢, S.MatchingsSuffice (h : S.Tuples) :=
  S.exists_generic_hall S.isGδ_isForest S.closedUnderExtensions_isForest

variable [MeasurableSpace X] [BorelSpace X]

theorem isGδ_forest_noInvariant :
    IsGδ {h : S.Tuples | S.IsForest h ∧ ¬S.HasInvariantProb h} :=
  S.isGδ_isForest.inter S.isOpen_noInvariantProb.isGδ

omit [Finite I] [IsCantor X] in
theorem closedUnderExtensions_forest_noInvariant :
    S.ClosedUnderExtensions {h : S.Tuples | S.IsForest h ∧ ¬S.HasInvariantProb h} :=
  fun h hh h' q hq => ⟨S.closedUnderExtensions_isForest h hh.1 h' q hq,
    S.closedUnderExtensions_noInvariantProb h hh.2 h' q hq⟩

/-- **Proposition 9.4, relative to the tuples that give a forest without parallel edges and have no
invariant Borel probability.** -/
theorem proposition94_noInvariant :
    ∃ 𝒢 : Set {h : S.Tuples | S.IsForest h ∧ ¬S.HasInvariantProb h}, IsGδ 𝒢 ∧ Dense 𝒢 ∧
      ∀ h ∈ 𝒢, S.MatchingsSuffice (h : S.Tuples) :=
  S.exists_generic_hall S.isGδ_forest_noInvariant S.closedUnderExtensions_forest_noInvariant

omit [MeasurableSpace X] [BorelSpace X] in
/-- If at least two labels are present at every vertex, the tuples with a clopen perfect matching form a
dense open subset of any such space of forests. -/
theorem isOpen_dense_matchable {T : Set S.Tuples} (hG : IsGδ T) (hT : S.ClosedUnderExtensions T)
    (hF : ∀ h ∈ T, S.IsForest h) (hdeg : ∀ x ∈ S.A ∪ S.B, 2 ≤ {i | S.Present i x}.ncard) :
    IsOpen {h : T | ∃ P, IsMatchingCover (S.label h) (S.A ∪ S.B) P} ∧
      Dense {h : T | ∃ P, IsMatchingCover (S.label h) (S.A ∪ S.B) P} := by
  refine ⟨(S.isOpen_matchable (S.isClopen_A.union S.isClopen_B)).preimage continuous_subtype_val, ?_⟩
  obtain ⟨𝒢, _, h2, h3⟩ := S.exists_generic_hall hG hT
  refine h2.mono fun h hh => (h3 h hh).both_sides.2 ⟨?_, ?_⟩
  · exact (hF h h.2).hall (fun x y hxy hx => (graph_side_A x y hxy).1 hx) fun x hx =>
      hdeg x (Or.inl hx)
  · exact (hF h h.2).hall (fun x y hxy hx => (graph_side_B x y hxy).1 hx) fun x hx =>
      hdeg x (Or.inr hx)

/-- **The remark at the end of Section 9.4.** Suppose that at least two labels are present at every
vertex. In both restricted spaces the tuples with a clopen perfect matching form a dense open set. -/
theorem proposition94_regular (hdeg : ∀ x ∈ S.A ∪ S.B, 2 ≤ {i | S.Present i x}.ncard) :
    (IsOpen {h : {h : S.Tuples | S.IsForest h} |
        ∃ P, IsMatchingCover (S.label (h : S.Tuples)) (S.A ∪ S.B) P} ∧
      Dense {h : {h : S.Tuples | S.IsForest h} |
        ∃ P, IsMatchingCover (S.label (h : S.Tuples)) (S.A ∪ S.B) P}) ∧
    IsOpen {h : {h : S.Tuples | S.IsForest h ∧ ¬S.HasInvariantProb h} |
        ∃ P, IsMatchingCover (S.label (h : S.Tuples)) (S.A ∪ S.B) P} ∧
      Dense {h : {h : S.Tuples | S.IsForest h ∧ ¬S.HasInvariantProb h} |
        ∃ P, IsMatchingCover (S.label (h : S.Tuples)) (S.A ∪ S.B) P} :=
  ⟨S.isOpen_dense_matchable S.isGδ_isForest S.closedUnderExtensions_isForest (fun _ h => h) hdeg,
    S.isOpen_dense_matchable S.isGδ_forest_noInvariant S.closedUnderExtensions_forest_noInvariant
      (fun _ h => h.1) hdeg⟩

end SideData

end Paper1
