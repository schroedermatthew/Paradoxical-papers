import Paper1.Paper
import Paper1.Trees

/-!
# Paper 1: Corollary 2.1 in the setup of Theorem A (Section 2.5)

In `corollary21_oriented` all labels go from `A` to the other side. Then `A` is clopen, and the chosen labels
match the points of `A` to distinct points of the other side. The corollary itself, with labels in either
direction, is `corollary21` in `Paper1/Statements.lean`. Both use the labels `attachLabel` of the enlarged graph.
-/

namespace Paper1

open Topology

variable {V ι : Type*} [TopologicalSpace V]

/-- **The labels of the enlarged graph** in the proof of Corollary 2.1: the old labels on the pairs
with the empty word, and the two labels that lead from a vertex to its children. -/
def attachLabel (h : ι → PartialHomeomorph V V) (A : Set V) :
    ι ⊕ Bool → PartialHomeomorph (Word × V) (Word × V)
  | Sum.inl i =>
    { toFun := fun p => (p.1, h i p.2)
      invFun := fun p => (p.1, (h i).symm p.2)
      source := {p | p.1 = Word.nil ∧ p.2 ∈ (h i).source}
      target := {p | p.1 = Word.nil ∧ p.2 ∈ (h i).target}
      map_source' := fun _ hp => ⟨hp.1, (h i).toPartialEquiv.map_source hp.2⟩
      map_target' := fun _ hp => ⟨hp.1, (h i).toPartialEquiv.map_target hp.2⟩
      left_inv' := fun _ hp => Prod.ext rfl ((h i).toPartialEquiv.left_inv hp.2)
      right_inv' := fun _ hp => Prod.ext rfl ((h i).toPartialEquiv.right_inv hp.2)
      continuousOn_toFun := continuousOn_fst.prodMk
        ((h i).continuousOn_toFun.comp continuousOn_snd fun _ hp => hp.2)
      continuousOn_invFun := continuousOn_fst.prodMk
        ((h i).continuousOn_invFun.comp continuousOn_snd fun _ hp => hp.2) }
  | Sum.inr b =>
    { toFun := childNode b
      invFun := fun p => (Word.tail p.1, p.2)
      source := {p | Branching Aᶜ p}
      target := {p | ∃ w, p.1 = Word.cons b w ∧ Branching Aᶜ (w, p.2)}
      map_source' := fun p hp => ⟨p.1, rfl, hp⟩
      map_target' := by
        rintro ⟨_, v⟩ ⟨w, rfl, hw⟩
        exact hw
      left_inv' := fun _ _ => rfl
      right_inv' := by
        rintro ⟨_, v⟩ ⟨w, rfl, _⟩
        rfl
      continuousOn_toFun := (((continuous_of_discreteTopology (f := Word.cons b)).comp
        continuous_fst).prodMk continuous_snd).continuousOn
      continuousOn_invFun := (((continuous_of_discreteTopology (f := Word.tail)).comp
        continuous_fst).prodMk continuous_snd).continuousOn }

/-- The labels of the enlarged graph define the enlarged graph. -/
theorem labelGraph_attachLabel (h : ι → PartialHomeomorph V V)
    (hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x) (A : Set V) :
    labelGraph (attachLabel h A) = attach (labelGraph h) Aᶜ := by
  have key : ∀ p q : Word × V, (∃ s, p ∈ (attachLabel h A s).source ∧ attachLabel h A s p = q) →
      (attach (labelGraph h) Aᶜ).Adj p q := by
    rintro ⟨w, v⟩ q ⟨i | b, hp, rfl⟩
    · obtain ⟨h1, h2⟩ := hp
      exact attach_adj.2 (Or.inl ⟨h1, h1, (hne i v h2).symm, Or.inl ⟨i, h2, rfl⟩⟩)
    · exact attach_adj.2 (Or.inr (Or.inl ⟨hp, b, rfl⟩))
  ext p q
  constructor
  · rintro ⟨_, h1 | h1⟩
    · exact key p q h1
    · exact (key q p h1).symm
  · intro hpq
    refine ⟨hpq.ne, ?_⟩
    rcases attach_adj.1 hpq with ⟨h1, h2, _, ⟨i, h3, h4⟩ | ⟨i, h3, h4⟩⟩ | ⟨h1, b, rfl⟩ | ⟨h1, b, rfl⟩
    · exact Or.inl ⟨Sum.inl i, ⟨h1, h3⟩, Prod.ext (h1.trans h2.symm) h4⟩
    · exact Or.inr ⟨Sum.inl i, ⟨h2, h3⟩, Prod.ext (h2.trans h1.symm) h4⟩
    · exact Or.inl ⟨Sum.inr b, h1, rfl⟩
    · exact Or.inr ⟨Sum.inr b, h1, rfl⟩

/-- The new labels satisfy (LS), because the sides are clopen. -/
theorem attachLabel_LS {h : ι → PartialHomeomorph V V} (hLS : LS h) {A : Set V} (hA : IsClopen A) :
    LS (attachLabel h A) := by
  classical
  intro p
  constructor
  · refine (((hLS p.2).1.image fun s => ((Sum.inl s.1 : ι ⊕ Bool), s.2)).union
      (Set.finite_range fun s : Bool × Bool => ((Sum.inr s.1 : ι ⊕ Bool), s.2))).subset ?_
    rintro ⟨i | b, σ⟩ hs
    · refine Or.inl ⟨(i, σ), ?_, rfl⟩
      cases σ
      · exact hs.2
      · exact hs.2
    · exact Or.inr ⟨(b, σ), rfl⟩
  · have h1 : ∀ᶠ u : Word × V in 𝓝 p, u.1 = p.1 :=
      continuous_fst.continuousAt.eventually ((isOpen_discrete {p.1}).mem_nhds rfl)
    have h2 := continuous_snd.continuousAt.eventually (hLS p.2).2
    have h3 : ∀ᶠ u : Word × V in 𝓝 p, (u.2 ∈ A ↔ p.2 ∈ A) := by
      by_cases hp : p.2 ∈ A
      · filter_upwards [continuous_snd.continuousAt.eventually (hA.2.mem_nhds hp)] with u hu
        exact ⟨fun _ => hp, fun _ => hu⟩
      · filter_upwards [continuous_snd.continuousAt.eventually (hA.compl.2.mem_nhds hp)] with u hu
        exact ⟨fun h => absurd h hu, fun h => absurd h hp⟩
    filter_upwards [h1, h2, h3] with u hu1 hu2 hu3
    have hB : ∀ w : Word, Branching Aᶜ (w, u.2) ↔ Branching Aᶜ (w, p.2) := fun w =>
      or_congr Iff.rfl (not_congr hu3)
    ext ⟨i | b, σ⟩
    · cases σ
      · exact and_congr (by rw [hu1]) (Set.ext_iff.1 hu2 (i, false))
      · exact and_congr (by rw [hu1]) (Set.ext_iff.1 hu2 (i, true))
    · cases σ
      · refine exists_congr fun w => and_congr (by rw [hu1]) (hB w)
      · change Branching Aᶜ (u.1, u.2) ↔ Branching Aᶜ (p.1, p.2)
        rw [hu1]
        exact hB _

/-- If every point of `A` has an outgoing label and no other point has one, then `A` is clopen by
(LS). -/
theorem isClopen_side {h : ι → PartialHomeomorph V V} (hLS : LS h) {A : Set V}
    (hA : ∀ v, v ∈ A ↔ ∃ i, v ∈ (h i).source) : IsClopen A := by
  have h1 : ∀ v, ∀ᶠ u in 𝓝 v, (u ∈ A ↔ v ∈ A) := fun v => by
    filter_upwards [(hLS v).2] with u hu
    rw [hA, hA]
    exact exists_congr fun i => Set.ext_iff.1 hu (i, true)
  constructor
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro v hv
    filter_upwards [h1 v] with u hu hu'
    exact hv (hu.1 hu')
  · rw [isOpen_iff_mem_nhds]
    intro v hv
    filter_upwards [h1 v] with u hu
    exact hu.2 hv

/-- **Corollary 2.1 in the setup of Theorem A.** The labels go from `A` to its complement
and satisfy (L), which here is (LS). Strict expansion is assumed only for the finite subsets of `A`.
Then there are clopen sets `P i` in the domains that partition `A`, and the images `h i (P i)` are
pairwise disjoint clopen sets with a clopen union. So the labels chosen at the points of `A` match
them to distinct points of the other side. The two sides are clopen, because every point of `A` has a
neighbor. -/
theorem corollary21_oriented [T2Space V] [RegularSpace V] [Countable V] {A : Set V}
    (h : ι → PartialHomeomorph V V) (hdom : ∀ i, (h i).source ⊆ A)
    (hran : ∀ i, (h i).target ⊆ Aᶜ) (hLS : LS h) {η : ℝ} (hη : 0 < η)
    (hH : ∀ E : Finset V, (∀ x ∈ E, x ∈ A) →
      (1 + η) * (E.card : ℝ) ≤ {y | ∃ x ∈ E, (labelGraph h).Adj x y}.ncard) :
    ∃ P : ι → Set V, (∀ i, P i ⊆ (h i).source ∧ IsClopen (P i) ∧ IsClopen (h i '' P i)) ∧
      (∀ a ∈ A, ∃! i, a ∈ P i) ∧ (∀ i j, i ≠ j → Disjoint (h i '' P i) (h j '' P j)) ∧
      IsClopen (⋃ i, h i '' P i) := by
  have hmap : ∀ i, ∀ x ∈ (h i).source, h i x ∈ (h i).target := fun i x hx =>
    (h i).toPartialEquiv.map_source hx
  have hne : ∀ i, ∀ x ∈ (h i).source, h i x ≠ x := fun i x hx e =>
    hran i (hmap i x hx) (by rw [e]; exact hdom i hx)
  have hbip : ∀ x y, (labelGraph h).Adj x y → (x ∈ A ↔ y ∉ A) := by
    rintro x y ⟨_, ⟨i, hx, rfl⟩ | ⟨i, hy, rfl⟩⟩
    · exact ⟨fun _ => hran i (hmap i x hx), fun _ => hdom i hx⟩
    · exact ⟨fun hx => absurd hx (hran i (hmap i y hy)), fun hn => absurd (hdom i hy) hn⟩
  have hA : IsClopen A := isClopen_side hLS fun v => by
    refine ⟨fun hv => ?_, fun ⟨i, hi⟩ => hdom i hi⟩
    have h1 := hH {v} fun x hx => by rwa [Finset.mem_singleton.1 hx]
    have h2 : {y | ∃ x ∈ ({v} : Finset V), (labelGraph h).Adj x y}.Nonempty := by
      by_contra h3
      rw [Set.not_nonempty_iff_eq_empty.1 h3, Set.ncard_empty, Finset.card_singleton] at h1
      norm_num at h1
      linarith
    obtain ⟨y, x, hx, _, ⟨i, hi, _⟩ | ⟨i, hi, e⟩⟩ := h2
    · exact ⟨i, by rwa [← Finset.mem_singleton.1 hx]⟩
    · exact absurd hv (hran i (by rw [← Finset.mem_singleton.1 hx, ← e]; exact hmap i y hi))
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
  have himg : ∀ i, h i '' {v | (Word.nil, v) ∈ P (Sum.inl i)} =
      {v | (Word.nil, v) ∈ attachLabel h A (Sum.inl i) '' P (Sum.inl i)} := by
    intro i
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(Word.nil, u), hu, rfl⟩
    · rintro ⟨⟨w, u⟩, hu, e⟩
      have h1 : w = Word.nil := congrArg Prod.fst e
      subst h1
      exact ⟨u, hu, congrArg Prod.snd e⟩
  have hsource : ∀ a ∈ A, ∀ s, (Word.nil, a) ∈ piece (attachLabel h A) P s →
      ∃ i, s = (Sum.inl i, true) := by
    rintro a ha ⟨i | b, _ | _⟩ hs
    · obtain ⟨p, hp, e⟩ := hs
      have h1 := (attachLabel h A (Sum.inl i)).toPartialEquiv.map_source ((hP _).1 hp)
      have h2 : (Word.nil, a) ∈ (attachLabel h A (Sum.inl i)).target := by
        rw [← e]
        exact h1
      exact absurd ha (hran i h2.2)
    · exact ⟨i, rfl⟩
    · obtain ⟨p, _, e⟩ := hs
      exact absurd (congrArg Prod.fst e) (Word.cons_ne_nil b p.1)
    · rcases (hP _).1 hs with h1 | h1
      · exact absurd rfl h1
      · exact absurd ha h1
  refine ⟨fun i => {v | (Word.nil, v) ∈ P (Sum.inl i)}, fun i => ⟨fun v hv => ((hP _).1 hv).2,
    (hP _).2.1.preimage hcont, ?_⟩, fun a ha => ?_, fun i j hij => ?_, ?_⟩
  · rw [himg]
    exact (hP _).2.2.preimage hcont
  · obtain ⟨s, hs, hu⟩ := huniq (Word.nil, a)
    obtain ⟨i, rfl⟩ := hsource a ha s hs
    exact ⟨i, hs, fun j hj => Sum.inl_injective (congrArg Prod.fst (hu (Sum.inl j, true) hj))⟩
  · rw [Set.disjoint_left]
    intro v hv hv'
    simp only [himg] at hv hv'
    obtain ⟨s, _, hu⟩ := huniq (Word.nil, v)
    have h1 := (hu (Sum.inl i, false) hv).trans (hu (Sum.inl j, false) hv').symm
    exact hij (Sum.inl_injective (congrArg Prod.fst h1))
  · -- the unused targets go to their own children
    have hopen : IsOpen (⋃ i, h i '' {v | (Word.nil, v) ∈ P (Sum.inl i)}) :=
      isOpen_iUnion fun i => by
        rw [himg]
        exact ((hP _).2.2.preimage hcont).2
    have hcompl : (⋃ i, h i '' {v | (Word.nil, v) ∈ P (Sum.inl i)})ᶜ =
        A ∪ ⋃ b, {v | (Word.nil, v) ∈ P (Sum.inr b)} := by
      ext v
      constructor
      · intro hv
        by_cases hvA : v ∈ A
        · exact Or.inl hvA
        · refine Or.inr (Set.mem_iUnion.2 ?_)
          obtain ⟨⟨i | b, _ | _⟩, hs, _⟩ := huniq (Word.nil, v)
          · exact absurd (Set.mem_iUnion.2 ⟨i, by rw [himg]; exact hs⟩) hv
          · exact absurd (hdom i ((hP _).1 hs).2) hvA
          · obtain ⟨p, _, e⟩ := hs
            exact absurd (congrArg Prod.fst e) (Word.cons_ne_nil b p.1)
          · exact ⟨b, hs⟩
      · intro hv hv'
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hv'
        rw [himg] at hi
        rcases hv with hv | hv
        · obtain ⟨j, hj⟩ := hsource v hv (Sum.inl i, false) hi
          exact Bool.noConfusion (congrArg Prod.snd hj)
        · obtain ⟨b, hb⟩ := Set.mem_iUnion.1 hv
          obtain ⟨s, _, hu⟩ := huniq (Word.nil, v)
          have h1 := (hu (Sum.inl i, false) hi).trans (hu (Sum.inr b, true) hb).symm
          exact Bool.noConfusion (congrArg Prod.snd h1)
    refine ⟨?_, hopen⟩
    rw [← isOpen_compl_iff, hcompl]
    exact hA.2.union (isOpen_iUnion fun b => ((hP _).2.1.preimage hcont).2)

end Paper1
