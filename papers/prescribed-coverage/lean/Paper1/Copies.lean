import Paper1.Hall
import Mathlib.MeasureTheory.MeasurableSpace.Defs

/-!
# Paper 1: one source copy, several target copies, and a finite set of moves

This is the graph of Section 8.1. The second half of Section 7.5 uses the same graph.
-/

namespace Paper1

/-- The copies: one source `Sheet.source`, and one target `Sheet.target j` for each tag `j`. -/
def Sheet (J : Type*) := Option J

namespace Sheet

variable {J : Type*}

instance : TopologicalSpace (Sheet J) := ⊥
instance : DiscreteTopology (Sheet J) := ⟨rfl⟩
instance [Countable J] : Countable (Sheet J) := inferInstanceAs (Countable (Option J))
instance : MeasurableSpace (Sheet J) := ⊤
instance : DiscreteMeasurableSpace (Sheet J) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The source copy. -/
def source : Sheet J := (none : Option J)

/-- The target copy with tag `j`. -/
def target (j : J) : Sheet J := (some j : Option J)

theorem target_inj {i j : J} (h : target i = target j) : i = j := Option.some.inj h

theorem target_ne (j : J) : target j ≠ source := Option.some_ne_none j

theorem eq_source_or (a : Sheet J) : a = source ∨ ∃ j, a = target j :=
  match a with
  | none => Or.inl rfl
  | some j => Or.inr ⟨j, rfl⟩

end Sheet

variable {Γ X J : Type*} [Group Γ] [MulAction Γ X]

/-- **A decomposition into copies** (Section 8.1), with moves in the finite set `S` and one copy for
each tag `j`. The pieces `P s j` partition `X`, so each point leaves once. For each `j` the translates
`s • P s j` partition `X`, so each point of each copy receives exactly one arrival. -/
structure IsDecomposition (S : Finset Γ) (P : Γ → J → Set X) : Prop where
  source : ∀ x, ∃! p : Γ × J, p.1 ∈ S ∧ x ∈ P p.1 p.2
  target : ∀ j z, ∃! s, s ∈ S ∧ z ∈ (fun x => s • x) '' P s j

/-- **The graph of the moves** (Section 8.1). A point `x` of the source copy is joined to the points
`s • x`, `s ∈ S`, of every target copy. -/
def copyGraph (J : Type*) (S : Finset Γ) : SimpleGraph (Sheet J × X) :=
  SimpleGraph.fromRel fun p q => p.1 = Sheet.source ∧ q.1 ≠ Sheet.source ∧ ∃ s ∈ S, s • p.2 = q.2

theorem copyGraph_adj {S : Finset Γ} {p q : Sheet J × X} : (copyGraph J S).Adj p q ↔
    (p.1 = Sheet.source ∧ q.1 ≠ Sheet.source ∧ ∃ s ∈ S, s • p.2 = q.2) ∨
      (q.1 = Sheet.source ∧ p.1 ≠ Sheet.source ∧ ∃ s ∈ S, s • q.2 = p.2) := by
  unfold copyGraph
  rw [SimpleGraph.fromRel_adj]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rintro rfl
  rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
  · exact h2 h1
  · exact h2 h1

theorem copyGraph_adj_source {S : Finset Γ} {x : X} {q : Sheet J × X} :
    (copyGraph J S).Adj (Sheet.source, x) q ↔ ∃ j, ∃ s ∈ S, q = (Sheet.target j, s • x) := by
  rw [copyGraph_adj]
  constructor
  · rintro (⟨_, h, s, hs, h'⟩ | ⟨_, h, _⟩)
    · obtain h1 | ⟨j, hj⟩ := Sheet.eq_source_or q.1
      · exact absurd h1 h
      · exact ⟨j, s, hs, Prod.ext hj h'.symm⟩
    · exact absurd rfl h
  · rintro ⟨j, s, hs, rfl⟩
    exact Or.inl ⟨rfl, Sheet.target_ne j, s, hs, rfl⟩

theorem copyGraph_adj_target {S : Finset Γ} {j : J} {z : X} {q : Sheet J × X} :
    (copyGraph J S).Adj (Sheet.target j, z) q ↔ q.1 = Sheet.source ∧ ∃ s ∈ S, s • q.2 = z := by
  rw [copyGraph_adj]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _, h'⟩)
    · exact absurd h (Sheet.target_ne j)
    · exact ⟨h, h'⟩
  · exact fun h => Or.inr ⟨h.1, Sheet.target_ne j, h.2⟩

theorem copyGraph_side {S : Finset Γ} (p q : Sheet J × X) (h : (copyGraph J S).Adj p q) :
    p ∈ {p : Sheet J × X | p.1 = Sheet.source} ↔ q ∉ {p : Sheet J × X | p.1 = Sheet.source} := by
  rcases copyGraph_adj.1 h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
  · exact ⟨fun _ => h2, fun _ => h1⟩
  · exact ⟨fun h3 => absurd h3 h2, fun h3 => absurd h1 h3⟩

theorem copyGraph_locFinite [Finite J] (S : Finset Γ) (p : Sheet J × X) :
    {q | (copyGraph J S).Adj p q}.Finite := by
  obtain ⟨a, x⟩ := p
  obtain rfl | ⟨j, rfl⟩ := Sheet.eq_source_or a
  · refine (((Set.finite_univ (α := J)).prod S.finite_toSet).image
      fun y => (Sheet.target y.1, y.2 • x)).subset fun q hq => ?_
    obtain ⟨j, s, hs, rfl⟩ := copyGraph_adj_source.1 hq
    exact ⟨(j, s), ⟨Set.mem_univ _, Finset.mem_coe.2 hs⟩, rfl⟩
  · refine (S.finite_toSet.image fun s => (Sheet.source, s⁻¹ • x)).subset fun q hq => ?_
    obtain ⟨h1, s, hs, h2⟩ := copyGraph_adj_target.1 hq
    exact ⟨s, Finset.mem_coe.2 hs, Prod.ext h1.symm (inv_smul_eq_iff.2 h2.symm)⟩

/-- Finite sets of source points have at least twice as many neighbors, because the identity move
gives each source point its own point in every target copy. -/
theorem card_neighbors_of_sources [Fintype J] {S : Finset Γ} (h1 : (1 : Γ) ∈ S)
    (hJ : 2 ≤ Fintype.card J) {E Y : Finset (Sheet J × X)} (hE : ∀ p ∈ E, p.1 = Sheet.source)
    (hY : ∀ p ∈ E, ∀ q, (copyGraph J S).Adj p q → q ∈ Y) : 2 * E.card ≤ Y.card := by
  classical
  have h : (E ×ˢ (Finset.univ : Finset J)).card ≤ Y.card := by
    refine Finset.card_le_card_of_injOn (fun x => (Sheet.target x.2, x.1.2)) ?_ ?_
    · intro x hx
      obtain ⟨hx, _⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hx)
      exact Finset.mem_coe.2 (hY _ hx _
        (copyGraph_adj.2 (Or.inl ⟨hE _ hx, Sheet.target_ne _, 1, h1, one_smul _ _⟩)))
    · intro x hx y hy h
      have hxs := hE _ (Finset.mem_product.1 (Finset.mem_coe.1 hx)).1
      have hys := hE _ (Finset.mem_product.1 (Finset.mem_coe.1 hy)).1
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h
      exact Prod.ext (Prod.ext (hxs.trans hys.symm) h4) (Sheet.target_inj h3)
  rw [Finset.card_product, Finset.card_univ] at h
  calc 2 * E.card ≤ Fintype.card J * E.card := Nat.mul_le_mul_right _ hJ
    _ = E.card * Fintype.card J := Nat.mul_comm _ _
    _ ≤ Y.card := h

/-- **The count of Section 8.1.** There are `m ≥ 2` target copies, and every finite set `F` has at
least `2 m |F|` images under the inverses of the moves. Then finite sets of either kind of vertices
have at least twice as many neighbors. -/
theorem hallOn_copyGraph [Fintype J] {S : Finset Γ} (h1 : (1 : Γ) ∈ S) (hJ : 2 ≤ Fintype.card J)
    (hS : ∀ F Z : Finset X, (∀ z ∈ F, ∀ s ∈ S, s⁻¹ • z ∈ Z) →
      2 * Fintype.card J * F.card ≤ Z.card) :
    HallOn (copyGraph J S : SimpleGraph (Sheet J × X)) Set.univ 1 := by
  classical
  intro E Y _ hY
  let Es := E.filter fun p => p.1 = Sheet.source
  let Et := E.filter fun p => ¬p.1 = Sheet.source
  let Ys := Y.filter fun p => p.1 = Sheet.source
  let Yt := Y.filter fun p => ¬p.1 = Sheet.source
  have h2 : 2 * Es.card ≤ Yt.card :=
    card_neighbors_of_sources h1 hJ (fun p hp => (Finset.mem_filter.1 hp).2) fun p hp q hpq =>
      Finset.mem_filter.2 ⟨hY p (Finset.mem_filter.1 hp).1 q (Set.mem_univ _) hpq,
        (copyGraph_side p q hpq).1 (Finset.mem_filter.1 hp).2⟩
  -- several targets can ask for the same source, but only `m` of them
  have h3 : 2 * Et.card ≤ Ys.card := by
    let F := Et.image Prod.snd
    have h4 : Et.card ≤ Fintype.card J * F.card := by
      have h5 : Et ⊆ ((Finset.univ : Finset J) ×ˢ F).image fun x => (Sheet.target x.1, x.2) := by
        rintro ⟨a, z⟩ hp
        obtain rfl | ⟨j, rfl⟩ := Sheet.eq_source_or a
        · exact absurd rfl (Finset.mem_filter.1 hp).2
        · exact Finset.mem_image.2 ⟨(j, z), Finset.mem_product.2
            ⟨Finset.mem_univ _, Finset.mem_image_of_mem Prod.snd hp⟩, rfl⟩
      calc Et.card ≤ _ := Finset.card_le_card h5
        _ ≤ ((Finset.univ : Finset J) ×ˢ F).card := Finset.card_image_le
        _ = _ := by rw [Finset.card_product, Finset.card_univ]
    have h6 := hS F (Ys.image Prod.snd) (by
      intro z hz s hs
      obtain ⟨⟨a, z'⟩, hp, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨hpE, hpt⟩ := Finset.mem_filter.1 hp
      exact Finset.mem_image.2 ⟨(Sheet.source, s⁻¹ • z'), Finset.mem_filter.2
        ⟨hY _ hpE _ (Set.mem_univ _)
          (copyGraph_adj.2 (Or.inr ⟨rfl, hpt, s, hs, smul_inv_smul s z'⟩)), rfl⟩, rfl⟩)
    calc 2 * Et.card ≤ 2 * (Fintype.card J * F.card) := Nat.mul_le_mul_left _ h4
      _ = 2 * Fintype.card J * F.card := by ring
      _ ≤ (Ys.image Prod.snd).card := h6
      _ ≤ Ys.card := Finset.card_image_le
  have h4 : Es.card + Et.card = E.card := Finset.card_filter_add_card_filter_not _
  have h5 : Ys.card + Yt.card = Y.card := Finset.card_filter_add_card_filter_not _
  have h6 : 2 * E.card ≤ Y.card := by omega
  have h7 : 2 * (E.card : ℝ) ≤ Y.card := by exact_mod_cast h6
  linarith

theorem tutteMargin_copyGraph [Fintype J] {S : Finset Γ} (h1 : (1 : Γ) ∈ S)
    (hJ : 2 ≤ Fintype.card J) (hS : ∀ F Z : Finset X, (∀ z ∈ F, ∀ s ∈ S, s⁻¹ • z ∈ Z) →
      2 * Fintype.card J * F.card ≤ Z.card) :
    TutteMargin (copyGraph J S : SimpleGraph (Sheet J × X)) Set.univ (1 / (2 + 1)) :=
  tutteMargin_of_hallOn (fun p _ q _ => copyGraph_side p q) zero_le_one (hallOn_copyGraph h1 hJ hS)

end Paper1
