import Paper1.Corollary21
import Paper1.Systems

/-!
# Paper 1: matchings along translations as systems of equations (Section 9.2)

The vertices lie in finitely many numbered copies of a space with a group action. Each of finitely many
labels translates a clopen part of one copy into a copy. A clopen matching along such labels is the
same as a clopen solution of a finite system of set equations.
-/

namespace Paper1

open Topology

/-! ### Matchings that cover a set -/

section Cover

variable {V ι : Type*} [TopologicalSpace V]

/-- **A clopen matching that covers `A`**, along the labels `h i`. The sets `P i` are clopen parts of the
domains, no vertex lies in two of the sets `P i` and `h i (P i)`, and every vertex of `A` lies in one of
them. If `A` contains the domains and the ranges, this is a perfect matching of `A`. -/
structure IsMatchingCover (h : ι → PartialHomeomorph V V) (A : Set V) (P : ι → Set V) : Prop where
  sub : ∀ i, P i ⊆ (h i).source
  clopen : ∀ i, IsClopen (P i)
  unique : ∀ v s t, v ∈ piece h P s → v ∈ piece h P t → s = t
  cover : ∀ v ∈ A, ∃ s, v ∈ piece h P s

/-- **An ordinary matching that covers `A`**, along the labels `h i`: the same conditions for arbitrary
sets `P i`. -/
structure IsOrdinaryCover (h : ι → PartialHomeomorph V V) (A : Set V) (P : ι → Set V) : Prop where
  sub : ∀ i, P i ⊆ (h i).source
  unique : ∀ v s t, v ∈ piece h P s → v ∈ piece h P t → s = t
  cover : ∀ v ∈ A, ∃ s, v ∈ piece h P s

theorem IsMatchingCover.ordinary {h : ι → PartialHomeomorph V V} {A : Set V} {P : ι → Set V}
    (hP : IsMatchingCover h A P) : IsOrdinaryCover h A P := ⟨hP.sub, hP.unique, hP.cover⟩

/-- **Strict Hall condition** for the finite subsets of `A`. -/
def StrictHall (G : SimpleGraph V) (A : Set V) (η : ℝ) : Prop :=
  ∀ E : Finset V, (∀ x ∈ E, x ∈ A) →
    (1 + η) * (E.card : ℝ) ≤ {y | ∃ x ∈ E, G.Adj x y}.ncard

/-- **The proof of Corollary 2.1 (matching one clopen side).** The labels may lead in either direction. The set
of all matched vertices is clopen too. In the setup of Theorem A, where all labels go from `A` to the other side,
`A` need not be assumed clopen (`corollary21_oriented`). -/
theorem exists_cover_of_side [T2Space V] [RegularSpace V] [Countable V] {A : Set V} (hA : IsClopen A)
    (h : ι → PartialHomeomorph V V) (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (hLS : LS h)
    (hbip : ∀ x y, (labelGraph h).Adj x y → (x ∈ A ↔ y ∉ A)) {η : ℝ} (hη : 0 < η)
    (hH : StrictHall (labelGraph h) A η) :
    ∃ P, IsMatchingCover h A P ∧ IsClopen (⋃ s, piece h P s) := by
  have hne' : ∀ s, ∀ p ∈ (attachLabel h A s).source, attachLabel h A s p ≠ p := by
    rintro (i | b) p hp e
    · exact hne i p.2 hp.2 (congrArg Prod.snd e)
    · exact childNode_ne b p e
  have hη' : 0 < min η 1 := lt_min hη one_pos
  obtain ⟨P, hP, huniq⟩ := theoremO (attachLabel h A) hne' (attachLabel_LS hLS hA)
    (e := min η 1 / (2 + min η 1)) (by positivity)
    (by rw [labelGraph_attachLabel h hne A]; exact tutteMargin_attach hbip hη hH)
  have hcont : Continuous fun v : V => (Word.nil, v) := continuous_const.prodMk continuous_id
  -- the pieces at an old vertex
  have hpiece : ∀ i b v, v ∈ piece h (fun i => {v | (Word.nil, v) ∈ P (Sum.inl i)}) (i, b) ↔
      (Word.nil, v) ∈ piece (attachLabel h A) P (Sum.inl i, b) := by
    rintro i (_ | _) v
    · constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨(Word.nil, u), hu, rfl⟩
      · rintro ⟨⟨w, u⟩, hu, e⟩
        have h1 : w = Word.nil := congrArg Prod.fst e
        subst h1
        exact ⟨u, hu, congrArg Prod.snd e⟩
    · exact Iff.rfl
  have hopen : ∀ s, IsOpen {v : V | (Word.nil, v) ∈ piece (attachLabel h A) P s} := by
    rintro ⟨s, _ | _⟩
    · exact (hP s).2.2.2.preimage hcont
    · exact (hP s).2.1.2.preimage hcont
  refine ⟨fun i => {v | (Word.nil, v) ∈ P (Sum.inl i)}, ⟨fun i v hv => ?_, fun i =>
    (hP (Sum.inl i)).2.1.preimage hcont, ?_, ?_⟩, ?_, ?_⟩
  · have h1 : (Word.nil, v) ∈ (attachLabel h A (Sum.inl i)).source := (hP (Sum.inl i)).1 hv
    exact h1.2
  · rintro v ⟨i, b⟩ ⟨j, d⟩ hs ht
    have h1 := (huniq (Word.nil, v)).unique ((hpiece i b v).1 hs) ((hpiece j d v).1 ht)
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
    exact Prod.ext (Sum.inl_injective h2) h3
  · intro a ha
    obtain ⟨⟨i | b, d⟩, hs, _⟩ := huniq (Word.nil, a)
    · exact ⟨(i, d), (hpiece i d a).2 hs⟩
    · cases d
      · obtain ⟨p, _, e⟩ := hs
        exact absurd (congrArg Prod.fst e) (Word.cons_ne_nil b p.1)
      · rcases (hP _).1 hs with h1 | h1
        · exact absurd rfl h1
        · exact absurd ha h1
  · -- the other vertices are matched to their own children
    have e : (⋃ s, piece h (fun i => {v | (Word.nil, v) ∈ P (Sum.inl i)}) s)ᶜ =
        ⋃ q : Bool × Bool, {v | (Word.nil, v) ∈ piece (attachLabel h A) P (Sum.inr q.1, q.2)} := by
      ext v
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists, Set.mem_setOf_eq]
      constructor
      · intro h1
        obtain ⟨⟨i | b, d⟩, hs, _⟩ := huniq (Word.nil, v)
        · exact absurd ((hpiece i d v).2 hs) (h1 (i, d))
        · exact ⟨(b, d), hs⟩
      · rintro ⟨q, hq⟩ ⟨i, d⟩ h1
        have h2 := (huniq (Word.nil, v)).unique hq ((hpiece i d v).1 h1)
        exact absurd (congrArg Prod.fst h2) Sum.inr_ne_inl
    rw [← isOpen_compl_iff, e]
    exact isOpen_iUnion fun q => hopen _
  · refine isOpen_iUnion fun ⟨i, b⟩ => ?_
    have e : piece h (fun i => {v | (Word.nil, v) ∈ P (Sum.inl i)}) (i, b) =
        {v | (Word.nil, v) ∈ piece (attachLabel h A) P (Sum.inl i, b)} := Set.ext (hpiece i b)
    rw [e]
    exact hopen _

end Cover

/-! ### Presentations -/

/-- **A presentation** as in Section 9.2, on the copies `J × Z` of `Z`: a clopen set of vertices, and
for each `i` the label `(src i, z) ↦ (tgt i, move i • z)` on the clopen set `dom i` in the copy `src i`.
Loops are excluded. -/
structure Presentation (Γ J I Z : Type*) [Group Γ] [MulAction Γ Z] [TopologicalSpace J]
    [TopologicalSpace Z] where
  /-- The set of vertices. -/
  vert : Set (J × Z)
  /-- The copy in which a label starts. -/
  src : I → J
  /-- The copy in which a label ends. -/
  tgt : I → J
  /-- The element of the group that a label uses. -/
  move : I → Γ
  /-- The domain of a label. -/
  dom : I → Set Z
  isClopen_vert : IsClopen vert
  isClopen_dom : ∀ i, IsClopen (dom i)
  src_mem : ∀ i, ∀ z ∈ dom i, (src i, z) ∈ vert
  tgt_mem : ∀ i, ∀ z ∈ dom i, (tgt i, move i • z) ∈ vert
  loopless : ∀ i, ∀ z ∈ dom i, (tgt i, move i • z) ≠ (src i, z)

namespace Presentation

variable {Γ J I Z Y : Type*} [Group Γ] [MulAction Γ Z] [MulAction Γ Y] [TopologicalSpace J]
  [TopologicalSpace Z] [TopologicalSpace Y] [ContinuousConstSMul Γ Z] [ContinuousConstSMul Γ Y]

/-- **The labels of a presentation**, as partial homeomorphisms. -/
def label (R : Presentation Γ J I Z) (i : I) : PartialHomeomorph (J × Z) (J × Z) where
  toFun p := (R.tgt i, R.move i • p.2)
  invFun p := (R.src i, (R.move i)⁻¹ • p.2)
  source := {p | p.1 = R.src i ∧ p.2 ∈ R.dom i}
  target := {p | p.1 = R.tgt i ∧ (R.move i)⁻¹ • p.2 ∈ R.dom i}
  map_source' p hp := ⟨rfl, by
    change (R.move i)⁻¹ • R.move i • p.2 ∈ R.dom i
    rw [inv_smul_smul]
    exact hp.2⟩
  map_target' _ hp := ⟨rfl, hp.2⟩
  left_inv' _ hp := Prod.ext hp.1.symm (inv_smul_smul _ _)
  right_inv' _ hp := Prod.ext hp.1.symm (smul_inv_smul _ _)
  continuousOn_toFun :=
    (continuous_const.prodMk ((continuous_const_smul _).comp continuous_snd)).continuousOn
  continuousOn_invFun :=
    (continuous_const.prodMk ((continuous_const_smul _).comp continuous_snd)).continuousOn

theorem label_ne (R : Presentation Γ J I Z) : ∀ i, ∀ p ∈ (R.label i).source, R.label i p ≠ p := by
  rintro i ⟨_, z⟩ ⟨rfl, hz⟩
  exact R.loopless i z hz

/-- Finitely many labels with clopen domains satisfy (LS). -/
theorem label_LS [Finite I] [DiscreteTopology J] (R : Presentation Γ J I Z) : LS R.label := by
  have hcl : ∀ s, IsClopen (signedDom R.label s) := by
    rintro ⟨i, _ | _⟩
    · exact ((isClopen_discrete {R.tgt i}).preimage continuous_fst).inter
        ((R.isClopen_dom i).preimage ((continuous_const_smul (R.move i)⁻¹).comp continuous_snd))
    · exact ((isClopen_discrete {R.src i}).preimage continuous_fst).inter
        ((R.isClopen_dom i).preimage continuous_snd)
  intro v
  refine ⟨Set.toFinite _, ?_⟩
  have h1 : ∀ s, ∀ᶠ u in 𝓝 v, (u ∈ signedDom R.label s ↔ v ∈ signedDom R.label s) := by
    intro s
    by_cases h : v ∈ signedDom R.label s
    · filter_upwards [(hcl s).2.mem_nhds h] with u hu
      exact iff_of_true hu h
    · filter_upwards [(hcl s).compl.2.mem_nhds h] with u hu
      exact iff_of_false hu h
  filter_upwards [Filter.eventually_all.2 h1] with u hu
  exact Set.ext hu

/-- The edges of a presentation join vertices. -/
theorem adj_mem (R : Presentation Γ J I Z) {p q : J × Z} (h : (labelGraph R.label).Adj p q) :
    p ∈ R.vert ∧ q ∈ R.vert := by
  obtain ⟨_, ⟨i, hp, rfl⟩ | ⟨i, hq, rfl⟩⟩ := h
  · obtain ⟨_, z⟩ := p
    obtain ⟨rfl, hz⟩ := hp
    exact ⟨R.src_mem i z hz, R.tgt_mem i z hz⟩
  · obtain ⟨_, z⟩ := q
    obtain ⟨rfl, hz⟩ := hq
    exact ⟨R.tgt_mem i z hz, R.src_mem i z hz⟩

/-! ### The system of a matching -/

/-- The copy in which the piece `(i, true)`, a part of the domain, or the piece `(i, false)`, its image,
lies. -/
def copyOf (src tgt : I → J) : I × Bool → J
  | (i, true) => src i
  | (i, false) => tgt i

/-- The expressions for the two pieces of a label. The unknowns are the parts of the domains. -/
def pieceExpr (move : I → Γ) : I × Bool → SetExpr Γ (J ⊕ I) I
  | (i, true) => .unknown i
  | (i, false) => .move (move i) (.unknown i)

/-- Each unknown is contained in the domain of its label. -/
def domainEquation (i : I) : SetExpr Γ (J ⊕ I) I × SetExpr Γ (J ⊕ I) I :=
  (.inter (.unknown i) (.const (Sum.inr i)), .unknown i)

/-- Two pieces in the same copy are disjoint. -/
def disjointEquation (move : I → Γ) (q : (I × Bool) × (I × Bool)) :
    SetExpr Γ (J ⊕ I) I × SetExpr Γ (J ⊕ I) I :=
  (.inter (pieceExpr move q.1) (pieceExpr move q.2), .empty)

open Classical in
/-- The pieces in the copy `j` cover the constant set with the number `j`. -/
noncomputable def coverEquation [Fintype I] (src tgt : I → J) (move : I → Γ) (j : J) :
    SetExpr Γ (J ⊕ I) I × SetExpr Γ (J ⊕ I) I :=
  (.inter (.const (Sum.inl j)) (.unionList
    ((Finset.univ.filter fun a => copyOf src tgt a = j).toList.map (pieceExpr move))),
    .const (Sum.inl j))

open Classical in
/-- **The system of a matching** (Section 9.2). -/
noncomputable def matchingSystem [Fintype I] [Fintype J] (src tgt : I → J) (move : I → Γ) :
    System Γ (J ⊕ I) I :=
  Finset.univ.image domainEquation ∪
    ((Finset.univ.filter fun q : (I × Bool) × (I × Bool) => q.1 ≠ q.2 ∧
      copyOf src tgt q.1 = copyOf src tgt q.2).image (disjointEquation move) ∪
    Finset.univ.image (coverEquation src tgt move))

/-- The constants of the system: the set to be covered, copy by copy, and the domains. -/
def consts (R : Presentation Γ J I Z) (A : Set (J × Z)) : J ⊕ I → Set Z
  | Sum.inl j => {z | (j, z) ∈ A}
  | Sum.inr i => R.dom i

omit [TopologicalSpace J] [TopologicalSpace Z] [ContinuousConstSMul Γ Z] in
theorem solves_matchingSystem [Fintype I] [Fintype J] {src tgt : I → J} {move : I → Γ}
    {c : J ⊕ I → Set Z} {p : I → Set Z} : Solves (matchingSystem src tgt move) c p ↔
      (∀ i, p i ⊆ c (Sum.inr i)) ∧
      (∀ a b, a ≠ b → copyOf src tgt a = copyOf src tgt b → ∀ z,
        z ∈ (pieceExpr (J := J) move a).eval c p → z ∉ (pieceExpr (J := J) move b).eval c p) ∧
      ∀ j, ∀ z ∈ c (Sum.inl j), ∃ a, copyOf src tgt a = j ∧
        z ∈ (pieceExpr (J := J) move a).eval c p := by
  classical
  have h1 : ∀ i, (domainEquation (Γ := Γ) (J := J) i).1.eval c p =
      (domainEquation (Γ := Γ) (J := J) i).2.eval c p ↔ p i ⊆ c (Sum.inr i) := fun i =>
    Set.inter_eq_left
  have h2 : ∀ q : (I × Bool) × (I × Bool), (disjointEquation (J := J) move q).1.eval c p =
      (disjointEquation (J := J) move q).2.eval c p ↔ ∀ z,
        z ∈ (pieceExpr (J := J) move q.1).eval c p →
          z ∉ (pieceExpr (J := J) move q.2).eval c p := by
    intro q
    refine Set.eq_empty_iff_forall_notMem.trans (forall_congr' fun z => ?_)
    exact not_and
  have h3 : ∀ j, (coverEquation src tgt move j).1.eval c p =
      (coverEquation src tgt move j).2.eval c p ↔ ∀ z ∈ c (Sum.inl j), ∃ a,
        copyOf src tgt a = j ∧ z ∈ (pieceExpr (J := J) move a).eval c p := by
    intro j
    refine Set.inter_eq_left.trans (forall_congr' fun z => imp_congr Iff.rfl ?_)
    refine SetExpr.mem_eval_unionList.trans ?_
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, hz⟩
      exact ⟨a, ha, hz⟩
    · rintro ⟨a, ha, hz⟩
      exact ⟨_, ⟨a, ha, rfl⟩, hz⟩
  constructor
  · intro h
    refine ⟨fun i => (h1 i).1 (h _ ?_), fun a b hab hc => (h2 (a, b)).1 (h _ ?_), fun j =>
      (h3 j).1 (h _ ?_)⟩
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hab, hc⟩)))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  · rintro ⟨h4, h5, h6⟩ q hq
    rcases Finset.mem_union.1 hq with hq | hq
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hq
      exact (h1 i).2 (h4 i)
    · rcases Finset.mem_union.1 hq with hq | hq
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hq
        obtain ⟨_, h7, h8⟩ := Finset.mem_filter.1 hr
        exact (h2 r).2 (h5 _ _ h7 h8)
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hq
        exact (h3 j).2 (h6 j)

/-- The pieces of a matching, copy by copy. -/
theorem mem_piece_iff (R : Presentation Γ J I Z) {c : J ⊕ I → Set Z} (p : I → Set Z) (a : I × Bool)
    (v : J × Z) : v ∈ piece R.label (fun i => {q | q.1 = R.src i ∧ q.2 ∈ p i}) a ↔
      copyOf R.src R.tgt a = v.1 ∧ v.2 ∈ (pieceExpr (J := J) R.move a).eval c p := by
  obtain ⟨i, _ | _⟩ := a
  · obtain ⟨j, z⟩ := v
    constructor
    · rintro ⟨⟨_, x⟩, ⟨_, hx⟩, e⟩
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      exact ⟨e1, x, hx, e2⟩
    · rintro ⟨rfl, x, hx, e⟩
      exact ⟨(R.src i, x), ⟨rfl, hx⟩, Prod.ext rfl e⟩
  · exact ⟨fun ⟨h, h'⟩ => ⟨h.symm, h'⟩, fun ⟨h, h'⟩ => ⟨h.symm, h'⟩⟩

/-- **An ordinary matching along the labels solves the system by arbitrary sets.** -/
theorem solves_of_cover [Fintype I] [Fintype J] (R : Presentation Γ J I Z) {A : Set (J × Z)}
    {P : I → Set (J × Z)} (hP : IsOrdinaryCover R.label A P) :
    Solves (matchingSystem R.src R.tgt R.move) (R.consts A) fun i => {z | (R.src i, z) ∈ P i} := by
  have hPe : P = fun i => {q | q.1 = R.src i ∧ q.2 ∈ {z | (R.src i, z) ∈ P i}} := by
    funext i
    ext ⟨j, z⟩
    constructor
    · intro h
      obtain rfl : j = R.src i := (hP.sub i h).1
      exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩
      exact h
  refine solves_matchingSystem.2 ⟨fun i z hz => (hP.sub i hz).2, ?_, ?_⟩
  · intro a b hab hc z hz hz'
    refine hab (hP.unique (copyOf R.src R.tgt a, z) a b ?_ ?_)
    · rw [hPe]
      exact (R.mem_piece_iff _ a _).2 ⟨rfl, hz⟩
    · rw [hPe]
      exact (R.mem_piece_iff _ b _).2 ⟨hc.symm, hz'⟩
  · intro j z hz
    obtain ⟨a, ha⟩ := hP.cover (j, z) hz
    rw [hPe] at ha
    exact ⟨a, (R.mem_piece_iff _ a _).1 ha⟩

/-- **A clopen matching along the labels is a clopen solution of the system.** -/
theorem exists_cover_iff [Fintype I] [Fintype J] [DiscreteTopology J] (R : Presentation Γ J I Z)
    (A : Set (J × Z)) : (∃ P, IsMatchingCover R.label A P) ↔
      ∃ p : I → Set Z, (∀ i, IsClopen (p i)) ∧
        Solves (matchingSystem R.src R.tgt R.move) (R.consts A) p := by
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨_, fun i => (hP.clopen i).preimage (continuous_const.prodMk continuous_id),
      R.solves_of_cover hP.ordinary⟩
  · rintro ⟨p, hp, h⟩
    obtain ⟨h1, h2, h3⟩ := solves_matchingSystem.1 h
    refine ⟨fun i => {q | q.1 = R.src i ∧ q.2 ∈ p i}, fun i q hq => ⟨hq.1, h1 i hq.2⟩, fun i =>
      ((isClopen_discrete {R.src i}).preimage continuous_fst).inter
        ((hp i).preimage continuous_snd), ?_, ?_⟩
    · intro v a b ha hb
      by_contra hab
      obtain ⟨ha1, ha2⟩ := (R.mem_piece_iff p a v).1 ha
      obtain ⟨hb1, hb2⟩ := (R.mem_piece_iff p b v).1 hb
      exact h2 a b hab (ha1.trans hb1.symm) v.2 ha2 hb2
    · rintro ⟨j, z⟩ hv
      obtain ⟨a, ha⟩ := h3 j z hv
      exact ⟨a, (R.mem_piece_iff p a _).2 ha⟩

/-! ### Countable spaces -/

/-- A positive Tutte margin gives a clopen perfect matching of a presentation on a countable space. -/
theorem exists_cover_of_tutte [Finite I] [DiscreteTopology J] [Countable J] [Countable Z] [T2Space Z]
    [RegularSpace Z] (R : Presentation Γ J I Z) {e : ℝ} (he : 0 < e)
    (hT : TutteMargin (labelGraph R.label) R.vert e) :
    ∃ P, IsMatchingCover R.label R.vert P := by
  rcases isEmpty_or_nonempty I with hI | hI
  · -- without labels there are no vertices
    have hvert : ∀ v, v ∉ R.vert := by
      intro v hv
      obtain ⟨m, hm⟩ := exists_matching_of_tutte (G := labelGraph R.label) (W := R.vert)
        (fun a _ => by
          have e : {b | b ∈ R.vert ∧ (labelGraph R.label).Adj a b} = ∅ := by
            refine Set.eq_empty_of_forall_notMem fun b hb => ?_
            obtain ⟨_, _, ⟨i, _⟩ | ⟨i, _⟩⟩ := hb
            · exact hI.false i
            · exact hI.false i
          rw [e]
          exact Set.finite_empty) (hT.tutte he.le)
      obtain ⟨_, ⟨i, _⟩ | ⟨i, _⟩⟩ := hm.adj v hv
      · exact hI.false i
      · exact hI.false i
    exact ⟨fun _ => ∅, fun i => (hI.false i).elim, fun i => (hI.false i).elim, fun _ s =>
      (hI.false s.1).elim, fun v hv => absurd hv (hvert v)⟩
  · obtain ⟨P, hP, hsub, huniq⟩ := theoremO_on R.label R.label_ne R.label_LS R.isClopen_vert he hT
    refine ⟨P, fun i => (hP i).1, fun i => (hP i).2.1, fun v s t hs ht =>
      (huniq v (hsub s hs)).unique hs ht, fun v hv => ?_⟩
    obtain ⟨s, hs, _⟩ := huniq v hv
    exact ⟨s, hs⟩

end Presentation

end Paper1
