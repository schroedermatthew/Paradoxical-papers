import Paper9.TypeTheorems
import Paper9.MeanCyclic

/-! §2.1. Boundary checks for quotient types on empty sets and on the
one-point action. Two copies of the point cannot pack into one. -/

open Set
noncomputable section
namespace Paper9.Cut.Types

theorem empty_type {G X I : Type} [Group G] [MulAction G X] [Finite I]
    {C : Set X → Prop} (law : Law G C) (a : ∀ i : I, C {x | (x,i) ∈ (∅ : Set (X × I))}) :
    ofSet law (∅ : Set (X × I)) a = 0 := by
  symm
  apply (mk_eq law (A := none C) (B := stack ∅ a)).mpr
  exact rename G ⟨fun i => Empty.elim i,fun i => Empty.elim i⟩
    (fun _ i => Empty.elim i) (fun _ _ h => h.elim)

theorem point_borel : Almost (measurable_law (G := Unit) (X := Unit)) :=
  theoremA Amenable.of_finite

theorem point_clopen : Almost (clopen_law (G := Unit) (X := Unit)) :=
  theoremBa Amenable.of_finite

/-- Proposition 3 applies on this same nonempty space. -/
theorem point_three : Three (clopen_law (G := Unit) (X := Unit)) :=
  fun a b h => point_clopen a b 2 (by decide) h

example : Almost (clopen_law (G := Unit) (X := Unit)) :=
  proposition3_clopen point_three

example : Almost (measurable_law (G := Unit) (X := Unit)) :=
  proposition3_borel fun a b h => point_borel a b 2 (by decide) h

theorem two_not_one :
    let a := ofClopen Unit (univ : Set (Unit × Unit)) isClopen_univ
    ¬ (2 : ℕ) • a ≤ a := by
  intro a h
  have b := (clopen_iff Unit (univ : Set (Unit × Unit)) univ isClopen_univ isClopen_univ
    2 1 (by decide)).mp (by rw [one_smul]; exact h)
  obtain ⟨p⟩ := b
  have e := (p.inj 0 1 ((),()) ((),()) (mem_univ _) (mem_univ _)
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)).1
  exact (by decide : (0 : Fin 2) ≠ 1) e

end Paper9.Cut.Types
