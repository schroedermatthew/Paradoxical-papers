import Paper1.TheoremB
import Paper1.Trees

/-!
# Paper 1: two consequences of Theorem B (Section 7.5)

`theoremB_one_side` treats strict expansion on one side only. `baire_paradox` turns a paradoxical
decomposition with arbitrary pieces into one whose pieces have the property of Baire.
-/

namespace Paper1

open Topology

/-- The part of a comeager set in one copy is comeager in that copy. -/
theorem isMeagre_slice {S X : Type*} [TopologicalSpace S] [DiscreteTopology S] [TopologicalSpace X]
    {Y : Set (S × X)} (h : IsMeagre Yᶜ) (a : S) : IsMeagre {x | (a, x) ∈ Y}ᶜ := by
  refine h.preimage_of_isOpenMap (f := fun x : X => (a, x)) (continuous_const.prodMk continuous_id)
    fun O hO => ?_
  have h2 : (fun x : X => (a, x)) '' O = {a} ×ˢ O := by
    ext ⟨b, x⟩
    constructor
    · rintro ⟨u, hu, h⟩
      rw [← h]
      exact ⟨rfl, hu⟩
    · rintro ⟨h, hx⟩
      exact ⟨x, hx, Prod.ext (Set.mem_singleton_iff.1 h).symm rfl⟩
  rw [h2]
  exact (isOpen_discrete _).prod hO

/-! ### Matching one side -/

section OneSide

variable {V : Type*}

/-- **A Borel matching of `G ↾ Y`**, as a symmetric Borel relation. It need not cover all of `Y`. -/
structure IsBorelMatching [MeasurableSpace V] (G : SimpleGraph V) (Y : Set V) (M : Set (V × V)) :
    Prop where
  measurable : MeasurableSet M
  symm : ∀ v w, (v, w) ∈ M → (w, v) ∈ M
  edge : ∀ v w, (v, w) ∈ M → v ∈ Y ∧ w ∈ Y ∧ G.Adj v w
  unique : ∀ v w w', (v, w) ∈ M → (v, w') ∈ M → w = w'

/-- The enlarged graph is Borel. -/
theorem measurableSet_attach [MeasurableSpace V] [StandardBorelSpace V] {G : SimpleGraph V}
    (hG : MeasurableSet {p : V × V | G.Adj p.1 p.2}) {B : Set V} (hB : MeasurableSet B) :
    MeasurableSet {p : (Word × V) × (Word × V) | (attach G B).Adj p.1 p.2} := by
  have hchild : ∀ b, Measurable (childNode (V := V) b) := fun b =>
    ((measurable_of_countable (Word.cons b)).comp measurable_fst).prodMk measurable_snd
  have hnil : MeasurableSet {p : Word × V | p.1 = Word.nil} :=
    (MeasurableSet.of_discrete (s := ({Word.nil} : Set Word))).preimage measurable_fst
  have hbr : MeasurableSet {p : Word × V | Branching B p} :=
    hnil.compl.union (hB.preimage measurable_snd)
  have e : {p : (Word × V) × (Word × V) | (attach G B).Adj p.1 p.2} =
      ({p | p.1.1 = Word.nil} ∩ ({p | p.2.1 = Word.nil} ∩ {p | G.Adj p.1.2 p.2.2})) ∪
        (({p | Branching B p.1} ∩ ⋃ b, {p | p.2 = childNode b p.1}) ∪
          ({p | Branching B p.2} ∩ ⋃ b, {p | p.1 = childNode b p.2})) := by
    ext p
    simp only [Set.mem_setOf_eq, attach_adj, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion]
  rw [e]
  refine ((hnil.preimage measurable_fst).inter ((hnil.preimage measurable_snd).inter
    (hG.preimage ((measurable_snd.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_snd))))).union
    (((hbr.preimage measurable_fst).inter (MeasurableSet.iUnion fun b => ?_)).union
      ((hbr.preimage measurable_snd).inter (MeasurableSet.iUnion fun b => ?_)))
  · exact measurableSet_eq_fun measurable_snd ((hchild b).comp measurable_fst)
  · exact measurableSet_eq_fun measurable_fst ((hchild b).comp measurable_snd)

/-- The enlarged graph is locally finite. -/
theorem attach_locFinite {G : SimpleGraph V} (hlf : ∀ v, {w | G.Adj v w}.Finite) (B : Set V)
    (p : Word × V) : {q | (attach G B).Adj p q}.Finite := by
  refine ((((hlf p.2).image fun w => (Word.nil, w)).union
    (Set.finite_range fun b => childNode b p)).union
      (Set.finite_singleton (Word.tail p.1, p.2))).subset ?_
  intro q hq
  rcases attach_adj.1 hq with ⟨_, h2, h3⟩ | ⟨_, b, rfl⟩ | ⟨_, b, rfl⟩
  · exact Or.inl (Or.inl ⟨q.2, h3, Prod.ext h2.symm rfl⟩)
  · exact Or.inl (Or.inr ⟨b, rfl⟩)
  · exact Or.inr rfl

theorem attach_reachable {G : SimpleGraph V} {B : Set V} {v w : V} (h : G.Reachable v w) :
    (attach G B).Reachable (Word.nil, v) (Word.nil, w) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hadj _ ih => exact (attach_adj_old.2 hadj).reachable.trans ih

/-- **Theorem B for the strict Hall inequality on both sides** (Section 1.2). By Lemma 3.1 the graph has
the Tutte margin `η / (2 + η)`. The sides can be arbitrary sets, so no Borel choice of sides is used. -/
theorem theoremB_hall [MeasurableSpace V] [StandardBorelSpace V] (G : SimpleGraph V)
    (hG : MeasurableSet {p : V × V | G.Adj p.1 p.2}) (hlf : ∀ v, {w | G.Adj v w}.Finite)
    {A : Set V} (hbip : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) {η : ℝ} (hη : 0 < η)
    (hH : HallMargin G A η) {𝒯 : Set (TopologicalSpace V)} (h𝒯 : 𝒯.Countable)
    (hP : ∀ t ∈ 𝒯, @PolishSpace V t) (hB : ∀ t ∈ 𝒯, @BorelSpace V t _)
    {𝒞 : Set G.ConnectedComponent} (h𝒞 : 𝒞.Countable) :
    ∃ Y : Set V, MeasurableSet Y ∧ IsInvariant G Y ∧ (∀ c ∈ 𝒞, c.supp ⊆ Y) ∧
      (∀ t ∈ 𝒯, @IsMeagre V t Yᶜ) ∧ ∃ M, IsBorelPerfectMatching G Y M := by
  have he : 0 < η / (2 + η) := by positivity
  exact theoremB G hG hlf he le_rfl
    (T_iff.2 ((cutoffMargin_one_iff he.le).2 (tutteMargin_of_hallMargin hbip hη.le hH))) h𝒯 hP hB h𝒞

/-- **Matching one side** (Section 7.5). `A` is a Borel side of a locally finite Borel graph, and
strict Hall expansion holds for the finite subsets of `A`. There is an invariant Borel set `Y` with
all the coverage properties of Theorem B, and a Borel matching of `G ↾ Y` that covers `A ∩ Y`. -/
theorem theoremB_one_side [MeasurableSpace V] [StandardBorelSpace V] (G : SimpleGraph V)
    (hG : MeasurableSet {p : V × V | G.Adj p.1 p.2}) (hlf : ∀ v, {w | G.Adj v w}.Finite)
    {A : Set V} (hA : MeasurableSet A) (hbip : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) {η : ℝ}
    (hη : 0 < η) (hH : ∀ E : Finset V, (∀ x ∈ E, x ∈ A) →
      (1 + η) * (E.card : ℝ) ≤ {y | ∃ x ∈ E, G.Adj x y}.ncard)
    {𝒯 : Set (TopologicalSpace V)} (h𝒯 : 𝒯.Countable) (hP : ∀ t ∈ 𝒯, @PolishSpace V t)
    (hB : ∀ t ∈ 𝒯, @BorelSpace V t _) {𝒞 : Set G.ConnectedComponent} (h𝒞 : 𝒞.Countable) :
    ∃ Y : Set V, MeasurableSet Y ∧ IsInvariant G Y ∧ (∀ c ∈ 𝒞, c.supp ⊆ Y) ∧
      (∀ t ∈ 𝒯, @IsMeagre V t Yᶜ) ∧
      ∃ M, IsBorelMatching G Y M ∧ ∀ v ∈ A ∩ Y, ∃ w, (v, w) ∈ M := by
  have hη' : 0 < min η 1 := lt_min hη one_pos
  have he : 0 < min η 1 / (2 + min η 1) := by positivity
  have hT : T (attach G Aᶜ) (min η 1 / (2 + min η 1)) 1 :=
    T_iff.2 ((cutoffMargin_one_iff he.le).2 (tutteMargin_attach hbip hη hH))
  -- each topology on `V` gives one on the enlarged space
  let 𝒯' : Set (TopologicalSpace (Word × V)) :=
    (fun t => @instTopologicalSpaceProd Word V inferInstance t) '' 𝒯
  have hP' : ∀ t' ∈ 𝒯', @PolishSpace (Word × V) t' := by
    rintro _ ⟨t, ht, rfl⟩
    letI := t
    haveI := hP t ht
    exact inferInstanceAs (PolishSpace (Word × V))
  have hB' : ∀ t' ∈ 𝒯', @BorelSpace (Word × V) t' _ := by
    rintro _ ⟨t, ht, rfl⟩
    letI := t
    haveI := hP t ht
    haveI := hB t ht
    exact inferInstanceAs (BorelSpace (Word × V))
  obtain ⟨Y', hYm, hYi, hYC, hYt, M', hM⟩ := theoremB (attach G Aᶜ)
    (measurableSet_attach hG hA.compl) (attach_locFinite hlf _) he le_rfl hT (h𝒯.image _) hP' hB'
    (h𝒞.image fun c =>
      (attach G Aᶜ).connectedComponentMk (Word.nil, c.nonempty_supp.some))
  have hYi' := isInvariant_iff.1 hYi
  have hold : Measurable fun v : V => (Word.nil, v) := measurable_const.prodMk measurable_id
  refine ⟨{v | (Word.nil, v) ∈ Y'}, hYm.preimage hold, isInvariant_iff.2 fun v w hvw hv =>
    hYi' _ _ (attach_adj_old.2 hvw) hv, fun c hc v hv => ?_, fun t ht => ?_,
    {p | ((Word.nil, p.1), (Word.nil, p.2)) ∈ M'},
    ⟨hM.measurable.preimage ((hold.comp measurable_fst).prodMk (hold.comp measurable_snd)),
      fun v w h => hM.symm _ _ h, fun v w h => ?_, fun v w w' h h' => ?_⟩, fun v hv => ?_⟩
  · refine hYC _ (Set.mem_image_of_mem _ hc) ?_
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    refine attach_reachable (SimpleGraph.ConnectedComponent.exact ?_)
    exact ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).1 hv).trans
      ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).1 c.nonempty_supp.some_mem).symm
  · letI := t
    exact isMeagre_slice (hYt _ ⟨t, ht, rfl⟩) Word.nil
  · obtain ⟨h1, h2, h3⟩ := hM.edge _ _ h
    exact ⟨h1, h2, attach_adj_old.1 h3⟩
  · obtain ⟨q, _, hu⟩ := hM.partner _ (hM.edge _ _ h).1
    exact congrArg Prod.snd ((hu _ h).trans (hu _ h').symm)
  · obtain ⟨⟨w, u⟩, hq, _⟩ := hM.partner _ hv.2
    obtain ⟨h1, _⟩ := attach_adj_source hv.1 (hM.edge _ _ hq).2.2
    have h1 : w = Word.nil := h1
    subst h1
    exact ⟨u, hq⟩

end OneSide

end Paper1
