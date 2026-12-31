import Paper1.ClopenCover
import Paper1.Returns

/-!
# Paper 1: the example of Section 6.5

`IsExample65` lists the statements of Section 6.5 about the space `Y` and the three sheets over it, and
`example65` says that there is such a space. The clopen perfect matching comes from Theorem C(c).
`example65_first_letter` writes down another clopen perfect matching of the same graph.
-/

namespace Paper1

open Topology

/-- **The statements of Section 6.5.** `Y` is an invariant Polish subspace of the boundary of the free group
`Γ` on two letters, with a free action, dense orbits and a closed copy of the space of binary sequences
(`IsCodedSpace`). Take two source sheets and one target sheet over `Y`, and join `y` on each source sheet to
all `g • y` with `g ∈ S²`, `S = {1, a, b}`.

* `margin`: this graph satisfies `T(1/3, 1)`.
* `cover`: clopen sets `K_j`, `j ≥ 1`, cover the three sheets. Different points of `K_j` have distance greater
  than `s_j = 2 t_j`, where `t_j = 13 j²`.
* `matching`: the labels have a clopen perfect matching. -/
structure IsExample65 (Y : SubMulAction (FreeGroup Bool) Boundary) : Prop extends IsCodedSpace Y where
  margin : T (sheetGraph (X := Y) twoMoves) (1 / 3) 1
  cover : ∃ K : ℕ → Set (ThreeSheets × Y), (∀ j, IsClopen (K j)) ∧ ⋃ j, K (j + 1) = Set.univ ∧
    ∀ j, ∀ x ∈ K (j + 1), ∀ y ∈ K (j + 1), x ≠ y →
      ((2 * (13 * (j + 1) ^ 2) : ℕ) : ℕ∞) < (sheetGraph (X := Y) twoMoves).edist x y
  matching : ∃ P : Bool × twoMoves → Set (ThreeSheets × Y),
    (∀ i, P i ⊆ (sheetMove twoMoves i).source ∧ IsClopen (P i) ∧
      IsClopen (sheetMove twoMoves i '' P i)) ∧
    ∀ v, ∃! s, v ∈ piece (sheetMove twoMoves) P s

/-- **The margins of the graph** (Section 6.5): Hall margin 1 over every invariant subspace of the
boundary. -/
theorem hallOn_boundary (Y : SubMulAction (FreeGroup Bool) Boundary) :
    HallOn (sheetGraph (X := Y) twoMoves) Set.univ 1 :=
  hallOn_sheetGraph (basicMoves_subset one_mem_basicMoves)
    (card_twoMoves (f := (Subtype.val : Y → Boundary)) fun _ _ => rfl)

/-- The property `T(1/3, 1)`, which is the Tutte margin `1/3`. -/
theorem T_boundary (Y : SubMulAction (FreeGroup Bool) Boundary) :
    T (sheetGraph (X := Y) twoMoves) (1 / 3) 1 := by
  have h := tutteMargin_sheetGraph (basicMoves_subset one_mem_basicMoves)
    (card_twoMoves (f := (Subtype.val : Y → Boundary)) fun _ _ => rfl)
  rw [T_iff, cutoffMargin_one_iff (by norm_num)]
  norm_num at h
  exact h

namespace ClopenCover

variable {Λ : Type*} {θ : Λ → ℕ → ℕ} (C : ClopenCover Λ θ)

/-- **The three sheets of Section 6.5, from a clopen cover.** Name the sheets by an injective map `c`, and let
the bounds on these sheets be at least `2 s_j` with `s_j = 2 t_j` and `t_j = 13 j²`. The matching comes from
Theorem C(c) with `t_0 = 1`, `m_j = 1` and `e = 1/3`. -/
theorem isExample65 [Countable Λ] {c : ThreeSheets → Λ} (hc : Function.Injective c)
    (hθ : ∀ a j, 2 * (2 * (13 * (j + 1) ^ 2)) ≤ θ (c a) (j + 1)) : IsExample65 C.space := by
  have hsep : ∀ j, ∀ x ∈ C.placed c (j + 1), ∀ y ∈ C.placed c (j + 1), x ≠ y →
      ((2 * (13 * (j + 1) ^ 2) : ℕ) : ℕ∞) < (sheetGraph (X := C.space) twoMoves).edist x y := by
    intro j x hx y hy hxy
    refine C.placed_separated hc sheetGraph_length ?_ x hx y hy hxy
    rw [hx.1]
    exact hθ x.1 j
  refine ⟨C.isCodedSpace, T_boundary C.space, ⟨C.placed c, C.isClopen_placed c, C.iUnion_placed c, hsep⟩,
    ?_⟩
  obtain ⟨h1, h2⟩ := quadratic_cutoffs (e := 1 / 3) (C := 13) (m₀ := 1) (fun _ => 1) (by norm_num)
    (fun _ => le_rfl) (by norm_num)
  exact theoremC_c_everywhere isTopologicalBasis_isClopen (sheetMove twoMoves)
    (sheetMove_ne twoMoves) (sheetMove_LS twoMoves) (quadratic 1 13) (fun _ => 1) le_rfl
    (T_boundary C.space) (quadratic_mono (by norm_num)) (fun _ => le_rfl) h1 h2 (C.placed c)
    (fun j => (C.isClopen_placed c (j + 1)).1) hsep
    (fun j => return_bound_of_clopen (C.isClopen_placed c (j + 1)) (hsep j)) (C.iUnion_placed c)

end ClopenCover

/-- **Section 6.5.** There is a space `Y` with all the properties in `IsExample65`. -/
theorem example65 : ∃ Y : SubMulAction (FreeGroup Bool) Boundary, IsExample65 Y := by
  haveI : Nonempty ThreeSheets := ⟨ThreeSheets.target⟩
  obtain ⟨C⟩ := exists_clopenCover ThreeSheets fun _ j => 2 * (2 * (13 * j ^ 2))
  exact ⟨C.space, C.isExample65 Function.injective_id fun _ _ => le_rfl⟩

/-- **The matching of this example can also be written down.** On every invariant subspace of the boundary
the three sheets have a clopen perfect matching by a rule that uses only the moves `1, a, b`: on the source
sheet of a generator apply the generator, unless this cancels a letter. The graph may have more moves, for
example all moves in `S²`. -/
theorem example65_first_letter (Y : SubMulAction (FreeGroup Bool) Boundary)
    {M : Finset (FreeGroup Bool)} (hM : basicMoves ⊆ M) :
    ∃ P : Bool × M → Set (ThreeSheets × Y),
      (∀ i, P i ⊆ (sheetMove M i).source ∧ IsClopen (P i) ∧ IsClopen (sheetMove M i '' P i)) ∧
      ∀ v, ∃! s, v ∈ piece (sheetMove M) P s :=
  first_letter_matching (f := (Subtype.val : Y → Boundary)) hM (fun _ _ => rfl)
    continuous_subtype_val

end Paper1
