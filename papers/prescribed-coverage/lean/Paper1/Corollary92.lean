import Paper1.Ordinary
import Paper1.Theorem91

/-!
# Paper 1: Corollary 9.2, ordinary matching tests on a generic action

For an action with the property in Theorem 9.1 the ordinary conditions of Hall and Tutte, without any
margin, suffice for clopen matchings. This holds for all presentations at once.
-/

namespace Paper1

open Topology TopologicalSpace

/-- **The equivalences in Corollary 9.2**, for all presentations on finitely many numbered copies of a
space `Z` on which the group acts. -/
structure OrdinaryTestsSuffice (Γ Z : Type*) [Group Γ] [MulAction Γ Z] [TopologicalSpace Z]
    [ContinuousConstSMul Γ Z] : Prop where
  /-- Two sides `A` and `R.vert \ A`: a clopen perfect matching exists exactly when Hall's condition holds
  on both sides. The sides need not be clopen. -/
  hall_both_sides : ∀ (m r : ℕ) (R : Presentation Γ (Fin m) (Fin r) Z) (A : Set (Fin m × Z)),
    A ⊆ R.vert → (∀ p q, (labelGraph R.label).Adj p q → (p ∈ A ↔ q ∉ A)) →
      ((∃ P, IsMatchingCover R.label R.vert P) ↔
        Hall (labelGraph R.label) A ∧ Hall (labelGraph R.label) (R.vert \ A))
  /-- One clopen side `A`: a clopen matching that covers `A` exists exactly when Hall's condition holds on
  `A`. -/
  hall_one_side : ∀ (m r : ℕ) (R : Presentation Γ (Fin m) (Fin r) Z) (A : Set (Fin m × Z)),
    IsClopen A → (∀ p q, (labelGraph R.label).Adj p q → (p ∈ A ↔ q ∉ A)) →
      ((∃ P, IsMatchingCover R.label A P) ↔ Hall (labelGraph R.label) A)
  /-- Without sides: a clopen perfect matching exists exactly when deleting any finite set `S` of vertices
  leaves at most `|S|` finite odd components. -/
  tutte : ∀ (m r : ℕ) (R : Presentation Γ (Fin m) (Fin r) Z),
    (∃ P, IsMatchingCover R.label R.vert P) ↔ Tutte (labelGraph R.label) R.vert

/-- The partner function of a matching along the labels of a presentation. -/
theorem Presentation.exists_matching {Γ J I Z : Type*} [Group Γ] [MulAction Γ Z] [TopologicalSpace J]
    [TopologicalSpace Z] [ContinuousConstSMul Γ Z] (R : Presentation Γ J I Z) {A : Set (J × Z)}
    {P : I → Set (J × Z)} (hP : IsOrdinaryCover R.label A P) :
    ∃ W m, A ⊆ W ∧ W ⊆ R.vert ∧ IsMatchingOn (labelGraph R.label) W m := by
  obtain ⟨m, hm⟩ := hP.exists_matching R.label_ne
  exact ⟨{v | ∃ s, v ∈ piece R.label P s}, m, fun v hv => hP.cover v hv, fun v hv =>
    (R.adj_mem (hm.adj v hv)).1, hm⟩

variable {Γ X : Type*} [Group Γ] [Countable Γ] [TopologicalSpace X] [IsCantor X]

/-- For an action with the property in Theorem 9.1, an ordinary matching along the labels of a
presentation can be replaced by a clopen matching with the same labels. -/
theorem Act.ExtensionsSuffice.exists_cover {α : Act Γ X} (h : Act.ExtensionsSuffice.{0} α)
    {J I : Type*} [Finite J] [Finite I] [TopologicalSpace J] [DiscreteTopology J]
    (R : Presentation Γ J I α.Space) {A : Set (J × α.Space)} (hA : IsClopen A)
    {P : I → Set (J × α.Space)} (hP : IsOrdinaryCover R.label A P) :
    ∃ P, IsMatchingCover R.label A P := by
  haveI := Fintype.ofFinite J
  haveI := Fintype.ofFinite I
  refine (R.exists_cover_iff A).2 (h.of_dense (c := R.consts A) ?_
    (j := (MulActionHom.id Γ : α.Space →[Γ] α.Space)) Function.surjective_id.denseRange
    (R.solves_of_cover hP))
  rintro (j | i)
  · exact hA.preimage (continuous_const.prodMk continuous_id)
  · exact R.isClopen_dom i

/-- **Corollary 9.2 (ordinary matching tests on a generic action).** The action `α` on a Cantor space has
the property in Theorem 9.1, so it can be any action in the dense `G_δ` there. Then for all presentations
the ordinary conditions of Hall and Tutte decide whether there is a clopen matching. -/
theorem corollary92 {α : Act Γ X} (h : Act.ExtensionsSuffice.{0} α) :
    OrdinaryTestsSuffice Γ α.Space where
  hall_both_sides m r R A hAR hbip := by
    have hlf := labelGraph_finite R.label
    constructor
    · rintro ⟨P, hP⟩
      obtain ⟨W, m, hW, _, hm⟩ := R.exists_matching hP.ordinary
      exact ⟨hm.hall (hAR.trans hW) fun a _ => hlf a,
        hm.hall (Set.diff_subset.trans hW) fun a _ => hlf a⟩
    · rintro ⟨hA, hB⟩
      obtain ⟨m, hm⟩ := exists_matching_of_hall_both (fun a _ => hlf a)
        (fun x y hxy => (R.adj_mem hxy).2) hAR hbip hA hB
      obtain ⟨P, hP⟩ := exists_cover_of_matching hm
      exact h.exists_cover R R.isClopen_vert hP
  hall_one_side m r R A hA hbip := by
    have hlf := labelGraph_finite R.label
    constructor
    · rintro ⟨P, hP⟩
      obtain ⟨W, m, hW, _, hm⟩ := R.exists_matching hP.ordinary
      exact hm.hall hW fun a _ => hlf a
    · intro hH
      obtain ⟨W, m, hW, hm⟩ := exists_matching_of_hall (fun a _ => hlf a) hbip hH
      obtain ⟨P, hP⟩ := exists_cover_of_matching hm
      exact h.exists_cover R hA ⟨hP.sub, hP.unique, fun v hv => hP.cover v (hW hv)⟩
  tutte m r R := by
    constructor
    · rintro ⟨P, hP⟩
      obtain ⟨W, m, hW, hWR, hm⟩ := R.exists_matching hP.ordinary
      rw [hW.antisymm hWR]
      exact hm.tutte
    · intro hT
      obtain ⟨m, hm⟩ := exists_matching_of_tutte
        (fun a _ => (labelGraph_finite R.label a).subset fun b hb => hb.2) hT
      obtain ⟨P, hP⟩ := exists_cover_of_matching hm
      exact h.exists_cover R R.isClopen_vert hP

end Paper1
