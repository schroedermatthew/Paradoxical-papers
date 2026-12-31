import Paper1.Corollary92
import Paper1.Examples91
import Paper1.FreePieces

/-!
# Examples for Corollaries 9.2 and 9.3

1. For a generic minimal action of the integers the graph with the edges `{x, T x}` has a clopen perfect
   matching. Its components are infinite lines. So it satisfies Tutte's ordinary condition, but there is
   no positive margin: two vertices at distance `2k` cut off one odd component with `2k - 1` vertices.
2. For a generic action of the free group on two letters on a Cantor space `X`, exactly four clopen pieces
   are needed to make two copies of `X`.
-/

namespace Paper1

open Topology TopologicalSpace

/-- The presentation with one copy and the single label `T`, for a homeomorphism `T` without fixed
points. -/
def linePresentation {Z : Type*} [TopologicalSpace Z] [MulAction (Multiplicative ℤ) Z]
    (h : ∀ z : Z, addOne • z ≠ z) : Presentation (Multiplicative ℤ) (Fin 1) (Fin 1) Z where
  vert := Set.univ
  src _ := 0
  tgt _ := 0
  move _ := addOne
  dom _ := Set.univ
  isClopen_vert := isClopen_univ
  isClopen_dom _ := isClopen_univ
  src_mem _ _ _ := trivial
  tgt_mem _ _ _ := trivial
  loopless _ z _ e := h z (congrArg Prod.snd e)

/-- If the integers act freely, the graph of `T` satisfies Tutte's ordinary condition. -/
theorem tutte_linePresentation {Z : Type*} [TopologicalSpace Z] [MulAction (Multiplicative ℤ) Z]
    [ContinuousConstSMul (Multiplicative ℤ) Z] (hfree : IsFreeAction (Multiplicative ℤ) Z)
    (h : ∀ z : Z, addOne • z ≠ z) :
    Tutte (labelGraph (linePresentation h).label) (linePresentation h).vert := by
  obtain ⟨P, hP⟩ := exists_alternate_of_free hfree
  have h1 : ∀ v : Fin 1 × Z, v ∈ (linePresentation h).label 0 '' {v | v.2 ∈ P} ↔
      v.2 ∈ (fun z => addOne • z) '' P := by
    rintro ⟨j, z⟩
    obtain rfl : j = 0 := Subsingleton.elim _ _
    constructor
    · rintro ⟨v, hv, e⟩
      exact ⟨v.2, hv, congrArg Prod.snd e⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(0, x), hx, rfl⟩
  have hcov : IsOrdinaryCover (linePresentation h).label (linePresentation h).vert
      fun _ => {v | v.2 ∈ P} := by
    refine ⟨fun i v _ => ⟨Subsingleton.elim _ _, trivial⟩, ?_, ?_⟩
    · rintro v ⟨i, b⟩ ⟨j, d⟩ hs ht
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : j = 0 := Subsingleton.elim _ _
      cases b <;> cases d
      · rfl
      · exact absurd ((h1 v).1 hs) ((hP v.2).1 ht)
      · exact absurd ((h1 v).1 ht) ((hP v.2).1 hs)
      · rfl
    · intro v _
      by_cases hv : v.2 ∈ P
      · exact ⟨(0, true), hv⟩
      · exact ⟨(0, false), (h1 v).2 (not_not.1 fun h2 => hv ((hP v.2).2 h2))⟩
  obtain ⟨W, m, hW, hWR, hm⟩ := (linePresentation h).exists_matching hcov
  rw [hW.antisymm hWR]
  exact hm.tutte

/-- **An application of Corollary 9.2.** For a generic minimal action of the integers on a Cantor space
the graph with the edges `{x, T x}` has a clopen perfect matching. -/
theorem example92 (X : Type*) [TopologicalSpace X] [IsCantor X] :
    ∃ 𝒢 : Set (minimalActions (Multiplicative ℤ) X), IsGδ 𝒢 ∧ Dense 𝒢 ∧ ∀ α ∈ 𝒢,
      ∃ h : ∀ x : (α : Act (Multiplicative ℤ) X).Space, addOne • x ≠ x,
        ∃ P, IsMatchingCover (linePresentation h).label (linePresentation h).vert P := by
  haveI : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
  obtain ⟨𝒢, h1, h2, h3⟩ := theorem91_minimal.{0} (Γ := Multiplicative ℤ) (X := X)
  refine ⟨𝒢, h1, h2, fun α hα => ?_⟩
  haveI : MulAction.IsMinimal (Multiplicative ℤ) (α : Act (Multiplicative ℤ) X).Space := α.2
  have hfree := isFreeAction_of_isMinimal (Z := (α : Act (Multiplicative ℤ) X).Space)
  have h : ∀ x : (α : Act (Multiplicative ℤ) X).Space, addOne • x ≠ x := fun x hx => by
    have h4 : (1 : ℤ) = 0 := congrArg Multiplicative.toAdd (hfree addOne x hx)
    exact one_ne_zero h4
  exact ⟨h, ((corollary92 (h3 α hα).1).tutte 1 1 (linePresentation h)).2
    (tutte_linePresentation hfree h)⟩

/-- **An application of Corollary 9.3.** For a generic action of the free group on two letters on a Cantor
space `X`, the least number of clopen pieces that make two copies of `X` is `4`. -/
theorem example93 (X : Type*) [TopologicalSpace X] [IsCantor X] :
    ∃ 𝒢 : Set (Act (FreeGroup Bool) X), IsGδ 𝒢 ∧ Dense 𝒢 ∧ 𝒢.Nonempty ∧
      ∀ α ∈ 𝒢, pieceNumber (FreeGroup Bool) {E : Set α.Space | IsClopen E} 2 = 4 := by
  haveI : Countable (FreeGroup Bool) := (FreeGroup.toWord_injective (α := Bool)).countable
  obtain ⟨𝒢, h1, h2, h3⟩ := theorem91.{0} (Γ := FreeGroup Bool) (X := X)
  haveI : Nonempty (Act (FreeGroup Bool) X) := ⟨Act.equivHom.symm 1⟩
  exact ⟨𝒢, h1, h2, h2.nonempty, fun α hα =>
    corollary93_free (h3 α hα).1 (φ := MonoidHom.id (FreeGroup Bool)) Function.injective_id le_rfl⟩

end Paper1
