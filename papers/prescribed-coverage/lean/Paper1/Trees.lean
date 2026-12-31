import Paper1.Hall
import Mathlib.MeasureTheory.MeasurableSpace.Defs

/-!
# Paper 1: binary trees attached to the targets (Corollary 2.1 and Section 7.5)

The vertices of the enlarged graph are the pairs `(w, v)` of a finite binary word `w` and an old
vertex `v`. The pair with the empty word is `v` itself. Every pair with a nonempty word has two
children, and an old vertex has two children if it is a target. So there is a copy of the whole space for
every word. The trees over the sources are not attached to anything.
-/

namespace Paper1

/-- Finite binary words with the discrete topology. -/
def Word := List Bool

namespace Word

instance : TopologicalSpace Word := ⊥
instance : DiscreteTopology Word := ⟨rfl⟩
instance : Countable Word := inferInstanceAs (Countable (List Bool))
instance : MeasurableSpace Word := ⊤
instance : DiscreteMeasurableSpace Word := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The empty word. -/
def nil : Word := ([] : List Bool)

/-- Add a letter in front. -/
def cons (b : Bool) (w : Word) : Word := (List.cons b w : List Bool)

/-- Remove the first letter. -/
def tail (w : Word) : Word := (List.tail w : List Bool)

/-- The number of letters. -/
def len (w : Word) : ℕ := List.length w

theorem cons_inj {b c : Bool} {v w : Word} (h : cons b v = cons c w) : b = c ∧ v = w :=
  List.cons.inj h

theorem cons_ne_nil (b : Bool) (w : Word) : cons b w ≠ nil := List.cons_ne_nil b w

end Word

variable {V : Type*}

/-- The vertices with two children: all pairs with a nonempty word, and the old vertices in `B`. -/
def Branching (B : Set V) (p : Word × V) : Prop := p.1 ≠ Word.nil ∨ p.2 ∈ B

/-- The child with the new letter `b`. -/
def childNode (b : Bool) (p : Word × V) : Word × V := (Word.cons b p.1, p.2)

theorem childNode_ne (b : Bool) (p : Word × V) : childNode b p ≠ p := fun h =>
  Nat.succ_ne_self (Word.len p.1) (congrArg (fun q : Word × V => Word.len q.1) h)

theorem childNode_inj {b c : Bool} {p q : Word × V} (h : childNode b p = childNode c q) :
    b = c ∧ p = q := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  obtain ⟨h3, h4⟩ := Word.cons_inj h1
  exact ⟨h3, Prod.ext h4 h2⟩

/-- **The enlarged graph**: `G` with a binary tree attached to every vertex in `B`. -/
def attach (G : SimpleGraph V) (B : Set V) : SimpleGraph (Word × V) :=
  SimpleGraph.fromRel fun p q => (p.1 = Word.nil ∧ q.1 = Word.nil ∧ G.Adj p.2 q.2) ∨
    (Branching B p ∧ ∃ b, q = childNode b p)

theorem attach_adj {G : SimpleGraph V} {B : Set V} {p q : Word × V} : (attach G B).Adj p q ↔
    (p.1 = Word.nil ∧ q.1 = Word.nil ∧ G.Adj p.2 q.2) ∨
      (Branching B p ∧ ∃ b, q = childNode b p) ∨ (Branching B q ∧ ∃ b, p = childNode b q) := by
  unfold attach
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, (h | h) | (⟨h1, h2, h3⟩ | h)⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr (Or.inr h)
  · rintro (⟨h1, h2, h3⟩ | ⟨h, b, rfl⟩ | ⟨h, b, rfl⟩)
    · exact ⟨fun e => h3.ne (congrArg Prod.snd e), Or.inl (Or.inl ⟨h1, h2, h3⟩)⟩
    · exact ⟨(childNode_ne b p).symm, Or.inl (Or.inr ⟨h, b, rfl⟩)⟩
    · exact ⟨childNode_ne b q, Or.inr (Or.inr ⟨h, b, rfl⟩)⟩

/-- The new edges at an old vertex lead to new vertices, and a source has none. -/
theorem attach_adj_source {G : SimpleGraph V} {A : Set V} {v : V} (hv : v ∈ A) {q : Word × V}
    (h : (attach G Aᶜ).Adj (Word.nil, v) q) : q.1 = Word.nil ∧ G.Adj v q.2 := by
  rcases attach_adj.1 h with ⟨_, h2, h3⟩ | ⟨h1 | h1, _⟩ | ⟨_, b, h1⟩
  · exact ⟨h2, h3⟩
  · exact absurd rfl h1
  · exact absurd hv h1
  · exact absurd (congrArg Prod.fst h1).symm (Word.cons_ne_nil b q.1)

theorem attach_adj_old {G : SimpleGraph V} {B : Set V} {v w : V} :
    (attach G B).Adj (Word.nil, v) (Word.nil, w) ↔ G.Adj v w := by
  rw [attach_adj]
  constructor
  · rintro (⟨_, _, h⟩ | ⟨_, b, h⟩ | ⟨_, b, h⟩)
    · exact h
    · exact absurd (congrArg Prod.fst h).symm (Word.cons_ne_nil b _)
    · exact absurd (congrArg Prod.fst h).symm (Word.cons_ne_nil b _)
  · exact fun h => Or.inl ⟨rfl, rfl, h⟩

/-- **The count in the proof of Corollary 2.1**, for arbitrary finite sets. Every vertex outside `A`
has two children of its own, and the vertices in `A` have the old neighbors. -/
theorem hallOn_attach {G : SimpleGraph V} {A : Set V} {η : ℝ}
    (hH : ∀ E Y : Finset V, (∀ x ∈ E, x ∈ A) → (∀ x ∈ E, ∀ y, G.Adj x y → y ∈ Y) →
      (1 + η) * (E.card : ℝ) ≤ Y.card) : HallOn (attach G Aᶜ) Set.univ (min η 1) := by
  classical
  intro E Y _ hY
  let E₁ := E.filter fun p => Branching Aᶜ p
  let E₀ := E.filter fun p => ¬Branching Aᶜ p
  let Y₀ := Y.filter fun p => p.1 = Word.nil
  let Y₁ := Y.filter fun p => ¬p.1 = Word.nil
  have h0 : ∀ p ∈ E₀, p.1 = Word.nil ∧ p.2 ∈ A := fun p hp => by
    have h := (Finset.mem_filter.1 hp).2
    constructor
    · by_contra h1
      exact h (Or.inl h1)
    · by_contra h1
      exact h (Or.inr h1)
  -- the children
  have h1 : 2 * E₁.card ≤ Y₁.card := by
    have h : (E₁ ×ˢ (Finset.univ : Finset Bool)).card ≤ Y₁.card := by
      refine Finset.card_le_card_of_injOn (fun x => childNode x.2 x.1) ?_ ?_
      · intro x hx
        obtain ⟨hx, _⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hx)
        obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hx
        exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hY _ h2 _ (Set.mem_univ _)
          (attach_adj.2 (Or.inr (Or.inl ⟨h3, _, rfl⟩))), Word.cons_ne_nil _ _⟩)
      · intro x _ y _ h
        obtain ⟨h2, h3⟩ := childNode_inj h
        exact Prod.ext h3 h2
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at h
    omega
  -- the old neighbors
  have h2 : (1 + η) * (E₀.card : ℝ) ≤ Y₀.card := by
    have h3 : (E₀.image Prod.snd).card = E₀.card := Finset.card_image_of_injOn fun p hp q hq h =>
      Prod.ext ((h0 p (Finset.mem_coe.1 hp)).1.trans (h0 q (Finset.mem_coe.1 hq)).1.symm) h
    have h4 := hH (E₀.image Prod.snd) (Y₀.image Prod.snd)
      (by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
        exact (h0 p hp).2)
      (by
        intro x hx y hxy
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
        exact Finset.mem_image.2 ⟨(Word.nil, y), Finset.mem_filter.2
          ⟨hY p (Finset.mem_filter.1 hp).1 _ (Set.mem_univ _)
            (attach_adj.2 (Or.inl ⟨(h0 p hp).1, rfl, hxy⟩)), rfl⟩, rfl⟩)
    rw [h3] at h4
    exact h4.trans (by exact_mod_cast Finset.card_image_le)
  have h3 : E₁.card + E₀.card = E.card := Finset.card_filter_add_card_filter_not _
  have h4 : Y₀.card + Y₁.card = Y.card := Finset.card_filter_add_card_filter_not _
  have h5 : (E.card : ℝ) = E₁.card + E₀.card := by exact_mod_cast h3.symm
  have h6 : (Y.card : ℝ) = Y₀.card + Y₁.card := by exact_mod_cast h4.symm
  have h7 : 2 * (E₁.card : ℝ) ≤ Y₁.card := by exact_mod_cast h1
  have h8 : min η 1 * (E₁.card : ℝ) ≤ 1 * E₁.card :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
  have h9 : min η 1 * (E₀.card : ℝ) ≤ η * E₀.card :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
  rw [h5, h6]
  linarith

/-- The sources of the enlarged graph: the old ones, and the pairs with a word of odd length. -/
def attachSide (A : Set V) : Set (Word × V) :=
  {p | (p.1 = Word.nil ∧ p.2 ∈ A) ∨ Odd (Word.len p.1)}

theorem attach_side {G : SimpleGraph V} {A : Set V}
    (hbip : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (p q : Word × V) (h : (attach G Aᶜ).Adj p q) :
    p ∈ attachSide A ↔ q ∉ attachSide A := by
  have hold : ∀ p : Word × V, p.1 = Word.nil → (p ∈ attachSide A ↔ p.2 ∈ A) := by
    intro p hp
    have h1 : ¬Odd (Word.len p.1) := by
      rw [hp]
      exact Nat.not_odd_zero
    exact ⟨fun h => (h.resolve_right h1).2, fun h => Or.inl ⟨hp, h⟩⟩
  have hchild : ∀ (p : Word × V) (b : Bool), Branching Aᶜ p →
      (childNode b p ∈ attachSide A ↔ p ∉ attachSide A) := by
    intro p b hp
    have h1 : childNode b p ∈ attachSide A ↔ Odd (Word.len p.1 + 1) :=
      ⟨fun h => h.resolve_left fun h2 => Word.cons_ne_nil b p.1 h2.1, Or.inr⟩
    have h2 : p ∈ attachSide A ↔ Odd (Word.len p.1) :=
      ⟨fun h => h.resolve_left fun h2 => hp.elim (fun h3 => h3 h2.1) fun h3 => h3 h2.2, Or.inr⟩
    rw [h1, h2, Nat.odd_add_one]
  rcases attach_adj.1 h with ⟨h1, h2, h3⟩ | ⟨h1, b, rfl⟩ | ⟨h1, b, rfl⟩
  · rw [hold p h1, hold q h2]
    exact hbip _ _ h3
  · rw [hchild p b h1, not_not]
  · exact hchild q b h1

/-- With strict expansion of the finite sets of sources, the enlarged graph has a Tutte margin. -/
theorem tutteMargin_attach {G : SimpleGraph V} {A : Set V}
    (hbip : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) {η : ℝ} (hη : 0 < η)
    (hH : ∀ E : Finset V, (∀ x ∈ E, x ∈ A) →
      (1 + η) * (E.card : ℝ) ≤ {y | ∃ x ∈ E, G.Adj x y}.ncard) :
    TutteMargin (attach G Aᶜ) Set.univ (min η 1 / (2 + min η 1)) := by
  refine tutteMargin_of_hallOn (A := attachSide A) (fun p _ q _ => attach_side hbip p q)
    (le_min hη.le zero_le_one) (hallOn_attach fun E Y hE hY => (hH E hE).trans ?_)
  have h1 : {y | ∃ x ∈ E, G.Adj x y} ⊆ (Y : Set V) := by
    rintro y ⟨x, hx, hxy⟩
    exact Finset.mem_coe.2 (hY x hx y hxy)
  have h2 := Set.ncard_le_ncard h1 Y.finite_toSet
  rw [Set.ncard_coe_finset] at h2
  exact_mod_cast h2

end Paper1
