import Paper1.Boundary
import Paper1.Hall
import Paper1.Tarski
import Paper1.TheoremC

/-!
# Paper 1: two source sheets over one target sheet (Section 6.5)

The graph of Section 6.5 for an action of a group on a space `X`. Every point of two source sheets is joined
to its images under finitely many moves in one target sheet.

For the free group on `a` and `b` and the moves `1, a, b` the count comes from a matching that can be written
down: `firstMove_bijective`. On the source sheet of a generator we apply the generator, unless this cancels a
letter; then we stay where we are. These are the maps `φ_a` and `φ_b` of the text.
-/

namespace Paper1

open Topology

/-- The three sheets of Section 6.5: two source sheets and one target sheet. -/
inductive ThreeSheets : Type
  | source (l : Bool)
  | target
  deriving DecidableEq, Fintype

namespace ThreeSheets

instance : TopologicalSpace ThreeSheets := ⊥
instance : DiscreteTopology ThreeSheets := ⟨rfl⟩

end ThreeSheets

instance {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [ZeroDimensionalSpace X]
    [ZeroDimensionalSpace Y] : ZeroDimensionalSpace (X × Y) := by
  refine ZeroDimensionalSpace.of_isTopologicalBasis ?_
    ((isTopologicalBasis_isClopen (X := X)).prod (isTopologicalBasis_isClopen (X := Y)))
  rintro _ ⟨A, hA, B, hB, rfl⟩
  exact IsClopen.prod hA hB

section Moves

variable {Γ X : Type*} [Group Γ] [MulAction Γ X] [TopologicalSpace X] [ContinuousConstSMul Γ X]

/-- **The labels of Section 6.5.** The label with the source sheet `l` and the move `g` sends the point `x`
of that sheet to the point `g • x` of the target sheet. -/
def sheetMove (M : Finset Γ) (i : Bool × M) :
    PartialHomeomorph (ThreeSheets × X) (ThreeSheets × X) where
  toFun p := (ThreeSheets.target, (i.2 : Γ) • p.2)
  invFun p := (ThreeSheets.source i.1, (i.2 : Γ)⁻¹ • p.2)
  source := {p | p.1 = ThreeSheets.source i.1}
  target := {p | p.1 = ThreeSheets.target}
  map_source' _ _ := rfl
  map_target' _ _ := rfl
  left_inv' := by
    rintro ⟨_, x⟩ rfl
    exact Prod.ext rfl (inv_smul_smul _ _)
  right_inv' := by
    rintro ⟨_, x⟩ rfl
    exact Prod.ext rfl (smul_inv_smul _ _)
  continuousOn_toFun :=
    (continuous_const.prodMk ((continuous_const_smul _).comp continuous_snd)).continuousOn
  continuousOn_invFun :=
    (continuous_const.prodMk ((continuous_const_smul _).comp continuous_snd)).continuousOn

theorem sheetMove_ne (M : Finset Γ) :
    ∀ i, ∀ p ∈ (sheetMove (X := X) M i).source, sheetMove M i p ≠ p := by
  intro i p hp h
  have h1 : p.1 = ThreeSheets.source i.1 := hp
  have h2 : ThreeSheets.target = p.1 := congrArg Prod.fst h
  rw [h1] at h2
  exact ThreeSheets.noConfusion h2

/-- The label lists are constant on each sheet. -/
theorem sheetMove_LS (M : Finset Γ) : LS (sheetMove (X := X) M) := by
  intro v
  refine ⟨Set.toFinite _, ?_⟩
  have h : ∀ᶠ u : ThreeSheets × X in 𝓝 v, u.1 = v.1 :=
    continuous_fst.continuousAt.eventually ((isOpen_discrete {v.1}).mem_nhds rfl)
  filter_upwards [h] with u hu
  ext ⟨i, _ | _⟩
  · change u.1 = ThreeSheets.target ↔ v.1 = ThreeSheets.target
    rw [hu]
  · change u.1 = ThreeSheets.source i.1 ↔ v.1 = ThreeSheets.source i.1
    rw [hu]

/-- The graph of Section 6.5. -/
def sheetGraph (M : Finset Γ) : SimpleGraph (ThreeSheets × X) := labelGraph (sheetMove M)

theorem sheetGraph_adj {M : Finset Γ} {p q : ThreeSheets × X} : (sheetGraph M).Adj p q ↔
    (∃ l, ∃ g ∈ M, p.1 = ThreeSheets.source l ∧ q = (ThreeSheets.target, g • p.2)) ∨
      ∃ l, ∃ g ∈ M, q.1 = ThreeSheets.source l ∧ p = (ThreeSheets.target, g • q.2) := by
  have key : ∀ p q : ThreeSheets × X, (∃ i, p ∈ (sheetMove (X := X) M i).source ∧
      sheetMove M i p = q) ↔
        ∃ l, ∃ g ∈ M, p.1 = ThreeSheets.source l ∧ q = (ThreeSheets.target, g • p.2) := by
    intro p q
    constructor
    · rintro ⟨⟨l, g⟩, hp, rfl⟩
      exact ⟨l, g, g.2, hp, rfl⟩
    · rintro ⟨l, g, hg, hp, rfl⟩
      exact ⟨(l, ⟨g, hg⟩), hp, rfl⟩
  unfold sheetGraph labelGraph
  rw [SimpleGraph.fromRel_adj, key, key]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rintro rfl
  rcases h with ⟨l, g, _, h1, h2⟩ | ⟨l, g, _, h1, h2⟩
  · rw [h2] at h1
    exact ThreeSheets.noConfusion h1
  · rw [h2] at h1
    exact ThreeSheets.noConfusion h1

/-- A point over `x` on a source sheet is joined to the targets over all `g • x`. -/
theorem sheetGraph_adj_source {M : Finset Γ} {l : Bool} {x : X} {q : ThreeSheets × X} :
    (sheetGraph M).Adj (ThreeSheets.source l, x) q ↔
      ∃ g ∈ M, q = (ThreeSheets.target, g • x) := by
  rw [sheetGraph_adj]
  constructor
  · rintro (⟨_, g, hg, _, h⟩ | ⟨_, g, hg, _, h⟩)
    · exact ⟨g, hg, h⟩
    · exact ThreeSheets.noConfusion (congrArg Prod.fst h)
  · rintro ⟨g, hg, h⟩
    exact Or.inl ⟨l, g, hg, rfl, h⟩

theorem sheetGraph_adj_target {M : Finset Γ} {z : X} {q : ThreeSheets × X} :
    (sheetGraph M).Adj (ThreeSheets.target, z) q ↔
      ∃ l, ∃ g ∈ M, q = (ThreeSheets.source l, g⁻¹ • z) := by
  rw [sheetGraph_adj]
  constructor
  · rintro (⟨_, g, hg, h, _⟩ | ⟨l, g, hg, h1, h⟩)
    · exact ThreeSheets.noConfusion h
    · exact ⟨l, g, hg, Prod.ext h1 (eq_inv_smul_iff.2 (congrArg Prod.snd h).symm)⟩
  · rintro ⟨l, g, hg, rfl⟩
    exact Or.inr ⟨l, g, hg, rfl, Prod.ext rfl (smul_inv_smul g z).symm⟩

theorem sheetGraph_side {M : Finset Γ} (p q : ThreeSheets × X) (h : (sheetGraph M).Adj p q) :
    p ∈ {p : ThreeSheets × X | p.1 = ThreeSheets.target} ↔
      q ∉ {p : ThreeSheets × X | p.1 = ThreeSheets.target} := by
  change p.1 = _ ↔ ¬q.1 = _
  rcases sheetGraph_adj.1 h with ⟨l, g, _, h1, h2⟩ | ⟨l, g, _, h1, h2⟩
  · rw [h1, h2]
    simp
  · rw [h1, h2]
    simp

/-- **The count for the three sheets** (Section 6.5). A finite set of sources over `E` has at most `2 |E|`
members and at least `4 |E|` neighbors. Each target has two identity preimages of its own. -/
theorem hallOn_sheetGraph {M : Finset Γ} (h1 : (1 : Γ) ∈ M)
    (hM : ∀ E Z : Finset X, (∀ x ∈ E, ∀ g ∈ M, g • x ∈ Z) → 4 * E.card ≤ Z.card) :
    HallOn (sheetGraph M : SimpleGraph (ThreeSheets × X)) Set.univ 1 := by
  classical
  intro E Y _ hY
  let Et := E.filter fun p => p.1 = ThreeSheets.target
  let Es := E.filter fun p => ¬p.1 = ThreeSheets.target
  let Yt := Y.filter fun p => p.1 = ThreeSheets.target
  let Ys := Y.filter fun p => ¬p.1 = ThreeSheets.target
  -- sources
  have h2 : 2 * Es.card ≤ Yt.card := by
    let F := Es.image Prod.snd
    have h3 : Es.card ≤ 2 * F.card := by
      have h4 : Es ⊆ ((Finset.univ : Finset Bool) ×ˢ F).image
          fun x => (ThreeSheets.source x.1, x.2) := by
        rintro ⟨a, x⟩ hp
        cases a with
        | target => exact absurd rfl (Finset.mem_filter.1 hp).2
        | source l => exact Finset.mem_image.2 ⟨(l, x), Finset.mem_product.2
            ⟨Finset.mem_univ _, Finset.mem_image_of_mem Prod.snd hp⟩, rfl⟩
      calc Es.card ≤ _ := Finset.card_le_card h4
        _ ≤ ((Finset.univ : Finset Bool) ×ˢ F).card := Finset.card_image_le
        _ = 2 * F.card := by rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
    have h5 : 4 * F.card ≤ (Yt.image Prod.snd).card := by
      refine hM F _ fun x hx g hg => ?_
      obtain ⟨⟨a, x'⟩, hp, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨hpE, hps⟩ := Finset.mem_filter.1 hp
      cases a with
      | target => exact absurd rfl hps
      | source l =>
        exact Finset.mem_image.2 ⟨(ThreeSheets.target, g • x'), Finset.mem_filter.2
          ⟨hY _ hpE _ (Set.mem_univ _) (sheetGraph_adj_source.2 ⟨g, hg, rfl⟩), rfl⟩, rfl⟩
    have h6 : (Yt.image Prod.snd).card ≤ Yt.card := Finset.card_image_le
    omega
  -- targets
  have h3 : 2 * Et.card ≤ Ys.card := by
    have h4 : ((Finset.univ : Finset Bool) ×ˢ Et).card ≤ Ys.card := by
      refine Finset.card_le_card_of_injOn (fun x => (ThreeSheets.source x.1, x.2.2)) ?_ ?_
      · rintro ⟨l, ⟨a, z⟩⟩ hx
        obtain ⟨_, hx⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hx)
        obtain ⟨hpE, ha⟩ := Finset.mem_filter.1 hx
        have ha : a = ThreeSheets.target := ha
        subst ha
        refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hY _ hpE _ (Set.mem_univ _)
          (sheetGraph_adj_target.2 ⟨l, 1, h1, by rw [inv_one, one_smul]⟩), ?_⟩)
        exact fun h => ThreeSheets.noConfusion h
      · rintro ⟨l, ⟨a, z⟩⟩ hx ⟨l', ⟨a', z'⟩⟩ hx' h
        have ha : a = ThreeSheets.target :=
          (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_coe.1 hx)).2).2
        have ha' : a' = ThreeSheets.target :=
          (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_coe.1 hx')).2).2
        obtain ⟨h5, h6⟩ := Prod.ext_iff.1 h
        have h5 : l = l' := ThreeSheets.source.inj h5
        have h6 : z = z' := h6
        rw [ha, ha', h5, h6]
    rwa [Finset.card_product, Finset.card_univ, Fintype.card_bool] at h4
  have h4 : Et.card + Es.card = E.card := Finset.card_filter_add_card_filter_not _
  have h5 : Yt.card + Ys.card = Y.card := Finset.card_filter_add_card_filter_not _
  have h6 : 2 * E.card ≤ Y.card := by omega
  have h7 : 2 * (E.card : ℝ) ≤ Y.card := by exact_mod_cast h6
  linarith

theorem tutteMargin_sheetGraph {M : Finset Γ} (h1 : (1 : Γ) ∈ M)
    (hM : ∀ E Z : Finset X, (∀ x ∈ E, ∀ g ∈ M, g • x ∈ Z) → 4 * E.card ≤ Z.card) :
    TutteMargin (sheetGraph M : SimpleGraph (ThreeSheets × X)) Set.univ (1 / (2 + 1)) :=
  tutteMargin_of_hallOn (fun p _ q _ => sheetGraph_side p q) zero_le_one (hallOn_sheetGraph h1 hM)

end Moves

/-! ### Matching by first letters -/

section FirstLetter

variable {X : Type*} [MulAction (FreeGroup Bool) X]

/-- The moves `S = {1, a, b}` of Section 6.5. -/
def basicMoves : Finset (FreeGroup Bool) := {1, FreeGroup.of false, FreeGroup.of true}

/-- The moves `S² = {gh : g, h ∈ S}` of Section 6.5. -/
def twoMoves : Finset (FreeGroup Bool) := Finset.image₂ (· * ·) basicMoves basicMoves

theorem one_mem_basicMoves : (1 : FreeGroup Bool) ∈ basicMoves := Finset.mem_insert_self _ _

theorem of_mem_basicMoves (i : Bool) : FreeGroup.of i ∈ basicMoves := by
  cases i <;> simp [basicMoves]

theorem basicMoves_subset : basicMoves ⊆ twoMoves := fun g hg =>
  Finset.mem_image₂.2 ⟨g, hg, 1, one_mem_basicMoves, mul_one g⟩

theorem norm_le_of_mem_twoMoves {g : FreeGroup Bool} (hg : g ∈ twoMoves) : g.norm ≤ 2 := by
  have h : ∀ g ∈ basicMoves, FreeGroup.norm g ≤ 1 := by
    intro g hg
    simp only [basicMoves, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · rw [FreeGroup.norm_one]
      exact Nat.zero_le 1
    · exact (FreeGroup.norm_of _).le
    · exact (FreeGroup.norm_of _).le
  obtain ⟨g₁, h1, g₂, h2, rfl⟩ := Finset.mem_image₂.1 hg
  exact (FreeGroup.norm_mul_le g₁ g₂).trans (add_le_add (h g₁ h1) (h g₂ h2))

/-- **The rule.** On the source sheet of the generator `i` the point `x` is moved by `i`, unless the word
`f x` begins with the inverse of `i`. In that case `x` stays where it is. -/
def firstMove (f : X → Boundary) (i : Bool) (x : X) : FreeGroup Bool :=
  if f x 0 = (i, false) then 1 else FreeGroup.of i

theorem firstMove_mem (f : X → Boundary) (i : Bool) (x : X) : firstMove f i x ∈ basicMoves := by
  unfold firstMove
  split_ifs
  · exact one_mem_basicMoves
  · exact of_mem_basicMoves i

variable {f : X → Boundary}

/-- **Matching by first letters.** Let `f` be an equivariant map to the boundary, for example the inclusion
of an invariant subset. The rule matches the two source sheets with the target sheet: the partner of a
target `z` lies on the sheet named by the first letter of `f z`. -/
theorem firstMove_bijective (hf : ∀ (g : FreeGroup Bool) x, f (g • x) = g • f x) :
    Function.Bijective fun p : Bool × X => firstMove f p.1 p.2 • p.2 := by
  -- where the first letter leads back to
  let back : X → Bool × X := fun z =>
    ((f z 0).1, if (f z 0).2 then (FreeGroup.of (f z 0).1)⁻¹ • z else z)
  have hof : ∀ (i : Bool) x, f (FreeGroup.of i • x) = Boundary.push (i, true) (f x) := fun i x => by
    rw [hf]
    exact Boundary.smul_letter (i, true) (f x)
  have hinv : ∀ (i : Bool) x, f ((FreeGroup.of i)⁻¹ • x) = Boundary.push (i, false) (f x) :=
    fun i x => by
      rw [hf]
      exact Boundary.smul_letter (i, false) (f x)
  refine Function.bijective_iff_has_inverse.2 ⟨back, ?_, ?_⟩
  · rintro ⟨i, x⟩
    by_cases h : f x 0 = (i, false)
    · have h1 : firstMove f i x = 1 := if_pos h
      change back (firstMove f i x • x) = (i, x)
      rw [h1, one_smul]
      simp [back, h]
    · have h1 : firstMove f i x = FreeGroup.of i := if_neg h
      have h2 : f (FreeGroup.of i • x) 0 = (i, true) := by
        rw [hof]
        exact Boundary.push_zero h
      change back (firstMove f i x • x) = (i, x)
      rw [h1]
      simp [back, h2]
  · intro z
    change firstMove f (back z).1 (back z).2 • (back z).2 = z
    obtain ⟨i, s⟩ : ∃ l : Letter, f z 0 = l := ⟨_, rfl⟩
    obtain ⟨i, _ | _⟩ := i
    · have h1 : back z = (i, z) := by simp [back, s]
      rw [h1]
      have h2 : firstMove f i z = 1 := if_pos s
      rw [h2, one_smul]
    · have h1 : back z = (i, (FreeGroup.of i)⁻¹ • z) := by simp [back, s]
      rw [h1]
      have h2 : f ((FreeGroup.of i)⁻¹ • z) 0 ≠ (i, false) := by
        rw [hinv, Boundary.push_cancel (l := (i, false)) (by rw [s]; rfl)]
        have h3 := (f z).reduced 0
        rwa [s] at h3
      have h3 : firstMove f i ((FreeGroup.of i)⁻¹ • z) = FreeGroup.of i := if_neg h2
      rw [h3, smul_inv_smul]

/-- **The count for `S`** (Section 6.5): `|S E| ≥ 2 |E|`. Here `X` is any set with an equivariant map to the
boundary. For an invariant subset of the boundary freeness is not needed. -/
theorem card_basicMoves (hf : ∀ (g : FreeGroup Bool) x, f (g • x) = g • f x) (E Z : Finset X)
    (h : ∀ x ∈ E, ∀ g ∈ basicMoves, g • x ∈ Z) : 2 * E.card ≤ Z.card := by
  have h1 : ((Finset.univ : Finset Bool) ×ˢ E).card ≤ Z.card :=
    Finset.card_le_card_of_injOn (fun p => firstMove f p.1 p.2 • p.2)
      (fun p hp => h _ (Finset.mem_product.1 (Finset.mem_coe.1 hp)).2 _ (firstMove_mem f _ _))
      (firstMove_bijective hf).1.injOn
  rwa [Finset.card_product, Finset.card_univ, Fintype.card_bool] at h1

/-- **The count for `S²`** (Section 6.5): `|S² E| ≥ 4 |E|`. -/
theorem card_twoMoves (hf : ∀ (g : FreeGroup Bool) x, f (g • x) = g • f x) (E Z : Finset X)
    (h : ∀ x ∈ E, ∀ g ∈ twoMoves, g • x ∈ Z) : 4 * E.card ≤ Z.card := by
  classical
  let E' := Finset.image₂ (fun (g : FreeGroup Bool) (x : X) => g • x) basicMoves E
  have h1 := card_basicMoves hf E E' fun x hx g hg => Finset.mem_image₂.2 ⟨g, hg, x, hx, rfl⟩
  have h2 := card_basicMoves hf E' Z fun y hy g hg => by
    obtain ⟨g', hg', x, hx, rfl⟩ := Finset.mem_image₂.1 hy
    change g • g' • x ∈ Z
    rw [← mul_smul]
    exact h x hx _ (Finset.mem_image₂.2 ⟨g, hg, g', hg', rfl⟩)
  omega

/-- A free action has equivariant maps to every other action. -/
theorem exists_equivariant_of_free {Γ X Y : Type*} [Group Γ] [MulAction Γ X] [MulAction Γ Y]
    (hfree : IsFreeAction Γ X) (w : Y) : ∃ f : X → Y, ∀ (g : Γ) x, f (g • x) = g • f x := by
  let r : X → X := fun x => (Quotient.mk (MulAction.orbitRel Γ X) x).out
  have h1 : ∀ x, ∃ u : Γ, u • r x = x := fun x => by
    have h2 : (MulAction.orbitRel Γ X) x (r x) :=
      Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel Γ X) x)).symm
    exact MulAction.orbitRel_apply.1 h2
  have h2 : ∀ (g : Γ) x, r (g • x) = r x := fun g x =>
    congrArg Quotient.out (Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩))
  choose u hu using h1
  refine ⟨fun x => u x • w, fun g x => ?_⟩
  have h3 : ((g * u x)⁻¹ * u (g • x)) • r x = r x := by
    rw [mul_smul, inv_smul_eq_iff, mul_smul, hu, ← h2 g x, hu]
  have h4 : u (g • x) = g * u x := (inv_mul_eq_one.1 (hfree _ _ h3)).symm
  change u (g • x) • w = g • u x • w
  rw [h4, mul_smul]

instance : Nonempty Boundary :=
  have h : ((false, true) : Letter) ≠ bar (false, true) := by decide
  ⟨⟨fun _ => (false, true), fun _ => h⟩⟩

/-- **The counts of the text for a free action** (Section 6.5): `|S E| ≥ 2 |E|` and `|S² E| ≥ 4 |E|`. -/
theorem card_moves_of_free (hfree : IsFreeAction (FreeGroup Bool) X) (E Z : Finset X) :
    ((∀ x ∈ E, ∀ g ∈ basicMoves, g • x ∈ Z) → 2 * E.card ≤ Z.card) ∧
      ((∀ x ∈ E, ∀ g ∈ twoMoves, g • x ∈ Z) → 4 * E.card ≤ Z.card) := by
  obtain ⟨f, hf⟩ := exists_equivariant_of_free hfree (Classical.arbitrary Boundary)
  exact ⟨card_basicMoves hf E Z, card_twoMoves hf E Z⟩

variable [TopologicalSpace X] [ContinuousConstSMul (FreeGroup Bool) X]

/-- **A clopen matching that can be written down.** If the equivariant map `f` to the boundary is
continuous, the rule is a clopen perfect matching of the three sheets with the moves `1, a, b`. This
applies to every invariant subspace of the boundary. -/
theorem first_letter_matching {M : Finset (FreeGroup Bool)} (hM : basicMoves ⊆ M)
    (hf : ∀ (g : FreeGroup Bool) x, f (g • x) = g • f x) (hfc : Continuous f) :
    ∃ P : Bool × M → Set (ThreeSheets × X),
      (∀ i, P i ⊆ (sheetMove M i).source ∧ IsClopen (P i) ∧ IsClopen (sheetMove M i '' P i)) ∧
      ∀ v, ∃! s, v ∈ piece (sheetMove M) P s := by
  let P : Bool × M → Set (ThreeSheets × X) := fun i =>
    {p | p.1 = ThreeSheets.source i.1 ∧ firstMove f i.1 p.2 = i.2}
  have hclopen : ∀ (i : Bool) (g : FreeGroup Bool), IsClopen {x : X | firstMove f i x = g} := by
    intro i g
    have e : {x : X | firstMove f i x = g} =
        (fun x => f x 0) ⁻¹' {l | (if l = (i, false) then 1 else FreeGroup.of i) = g} := rfl
    rw [e]
    exact (isClopen_discrete _).preimage ((Boundary.continuous_letter 0).comp hfc)
  have himg : ∀ i, sheetMove M i '' P i =
      {p | p.1 = ThreeSheets.target ∧ firstMove f i.1 ((i.2 : FreeGroup Bool)⁻¹ • p.2) = i.2} := by
    intro i
    ext ⟨a, z⟩
    constructor
    · rintro ⟨⟨a', x⟩, ⟨_, h2⟩, h3⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h3
      refine ⟨rfl, ?_⟩
      change firstMove f i.1 ((i.2 : FreeGroup Bool)⁻¹ • (i.2 : FreeGroup Bool) • x) = i.2
      rw [inv_smul_smul]
      exact h2
    · rintro ⟨h1, h2⟩
      have h1 : a = ThreeSheets.target := h1
      subst h1
      exact ⟨(ThreeSheets.source i.1, (i.2 : FreeGroup Bool)⁻¹ • z), ⟨rfl, h2⟩,
        Prod.ext rfl (smul_inv_smul _ z)⟩
  refine ⟨P, fun i => ⟨fun p hp => hp.1, ?_, ?_⟩, ?_⟩
  · exact ((isClopen_discrete {ThreeSheets.source i.1}).preimage continuous_fst).inter
      ((hclopen _ _).preimage continuous_snd)
  · rw [himg]
    exact ((isClopen_discrete {ThreeSheets.target}).preimage continuous_fst).inter
      ((hclopen _ _).preimage ((continuous_const_smul _).comp continuous_snd))
  · rintro ⟨a, z⟩
    cases a with
    | source l =>
      refine ⟨((l, ⟨firstMove f l z, hM (firstMove_mem f l z)⟩), true), ⟨rfl, rfl⟩, ?_⟩
      rintro ⟨⟨l', g⟩, _ | _⟩ hs
      · obtain ⟨p, _, h⟩ := hs
        exact ThreeSheets.noConfusion (congrArg Prod.fst h)
      · obtain ⟨h1, h2⟩ := hs
        obtain rfl : l = l' := ThreeSheets.source.inj h1
        have h3 : g = ⟨firstMove f l z, hM (firstMove_mem f l z)⟩ := Subtype.ext h2.symm
        rw [h3]
    | target =>
      obtain ⟨hinj, hsurj⟩ := firstMove_bijective hf
      obtain ⟨⟨l, x⟩, hx⟩ := hsurj z
      refine ⟨((l, ⟨firstMove f l x, hM (firstMove_mem f l x)⟩), false),
        ⟨(ThreeSheets.source l, x), ⟨rfl, rfl⟩, Prod.ext rfl hx⟩, ?_⟩
      rintro ⟨⟨l', g⟩, _ | _⟩ hs
      · obtain ⟨⟨a, x'⟩, ⟨_, h2⟩, h3⟩ := hs
        have h2 : firstMove f l' x' = g := h2
        have h4 : (g : FreeGroup Bool) • x' = z := congrArg Prod.snd h3
        have h5 : (l', x') = (l, x) := hinj (by
          change firstMove f l' x' • x' = firstMove f l x • x
          rw [h2, h4]
          exact hx.symm)
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h5
        have h6 : g = ⟨firstMove f l' x', hM (firstMove_mem f l' x')⟩ := Subtype.ext h2.symm
        rw [h6]
      · exact ThreeSheets.noConfusion hs.1

end FirstLetter

/-- **Distance and word length** (Section 6.5). Suppose that every edge of a graph on sheets over `X` moves
the point of `X` by a group element of length at most `r`. Then points at distance at most `n` are related
by a group element of length at most `r n`. -/
theorem exists_smul_of_edist {Λ X : Type*} [MulAction (FreeGroup Bool) X] {G : SimpleGraph (Λ × X)}
    {r : ℕ} (hG : ∀ p q, G.Adj p q → ∃ g : FreeGroup Bool, g.norm ≤ r ∧ g • p.2 = q.2)
    {p : Λ × X} {n : ℕ} : ∀ {q : Λ × X}, G.edist p q ≤ n →
      ∃ g : FreeGroup Bool, g.norm ≤ r * n ∧ g • p.2 = q.2 := by
  intro q h
  rw [← mem_ball_univ_iff] at h
  induction n generalizing q with
  | zero =>
    have h : q = p := h
    refine ⟨1, ?_, ?_⟩
    · rw [FreeGroup.norm_one]
      exact Nat.zero_le _
    · rw [one_smul, h]
  | succ n ih =>
    have hr : r * (n + 1) = r + r * n := by ring
    rcases h with h | ⟨_, y, hy, hyq⟩
    · obtain ⟨g, h1, h2⟩ := ih h
      exact ⟨g, by omega, h2⟩
    · obtain ⟨g, h1, h2⟩ := ih hy
      obtain ⟨u, h3, h4⟩ := hG y q hyq
      refine ⟨u * g, ?_, ?_⟩
      · rw [hr]
        exact (FreeGroup.norm_mul_le u g).trans (add_le_add h3 h1)
      · rw [mul_smul, h2, h4]

/-- Every edge uses a move of length at most two, in one direction or the other. -/
theorem sheetGraph_length {X : Type*} [MulAction (FreeGroup Bool) X] [TopologicalSpace X]
    [ContinuousConstSMul (FreeGroup Bool) X] (p q : ThreeSheets × X)
    (h : (sheetGraph (X := X) twoMoves).Adj p q) :
    ∃ g : FreeGroup Bool, g.norm ≤ 2 ∧ g • p.2 = q.2 := by
  rcases sheetGraph_adj.1 h with ⟨_, u, hu, _, h3⟩ | ⟨_, u, hu, _, h3⟩
  · exact ⟨u, norm_le_of_mem_twoMoves hu, by rw [h3]⟩
  · refine ⟨u⁻¹, ?_, ?_⟩
    · rw [FreeGroup.norm_inv_eq]
      exact norm_le_of_mem_twoMoves hu
    · rw [h3, inv_smul_smul]

end Paper1
