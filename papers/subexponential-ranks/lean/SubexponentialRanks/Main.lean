import SubexponentialRanks.Extinction
import SubexponentialRanks.Stages
import SubexponentialRanks.Witness
import SubexponentialRanks.FirstMove

/-! # Theorem A, the simultaneous witness and Corollary 9 -/

open Set Filter Ordinal
open scoped Classical
noncomputable section
namespace SubexponentialRanks
open Removal
variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {R : X → X → Prop}

theorem theoremA_ca (G : LocallyFinite R) (F : LocallyFinite (flip R))
    (acyclic : ∀ x, ¬ Relation.TransGen R x x) (h : Tests R) :
    ∃ u, Ranks R u := by
  obtain ⟨w,m,t⟩ := h
  obtain ⟨i,l,b⟩ := extinction w G F m t (K R w) (decrease R w) (below R w)
  have c := next_lt l
  have empty : K R w (i+1) = ∅ :=
    subset_empty_iff.mp (by rw [← b]; exact decrease R w (by simp))
  obtain ⟨A⟩ := strata w G F m c empty
  have : Countable (i+1).ToType := Cardinal.countable_toType_of_lt_omega_one c
  have : Nonempty (i+1).ToType := ⟨Ordinal.ToType.mk ⟨i,mem_Iio.mpr (by simp)⟩⟩
  exact layers G F acyclic A

theorem theoremA (G : LocallyFinite R) (F : LocallyFinite (flip R))
    (acyclic : ∀ x, ¬ Relation.TransGen R x x) :
    ((∃ u, Ranks R u) ↔ ∃ w, Unbounded R w) ∧
      ((∃ w, Unbounded R w) ↔ Tests R) ∧ (Tests R ↔ (∃ u, Ranks R u)) := by
  have t := theoremA_ca G F acyclic
  exact ⟨lemma1 G,⟨theoremA_bc,fun h => (lemma1 G).mp (t h)⟩,t,(theoremA_forward G).2⟩

/-- All points and both directions fail on one subset for the given list.
The positive cap and rational base can depend on the task and point. -/
theorem common_witness (G : LocallyFinite R) (F : LocallyFinite (flip R))
    (acyclic : ∀ x, ¬ Relation.TransGen R x x) (h : ¬ ∃ u, Ranks R u)
    (w : ℕ → X → ℕ) (m : ∀ i, Measurable (w i)) :
    ∃ A : Set X, A.Nonempty ∧ InOneComponent R A ∧
      ∀ x ∈ A, ∀ j (b : Bool), ∃ i, 0 < i ∧ ∃ a : ℚ, 1 < a ∧
        ∀ t, ∃ n : ℕ, t ≤ n ∧
        (a:ℝ)^n ≤ (prefixes (if b then R else flip R) A (w j) i n x).ncard := by
  have no : ¬ TestsFor R w := fun t => h (theoremA_ca G F acyclic ⟨w,m,t⟩)
  unfold TestsFor at no
  push Not at no
  obtain ⟨A,e,c,t⟩ := no
  refine ⟨A,e,c,fun x hx j b => exponential ?_⟩
  cases b
  · exact (t x hx j).2
  exact (t x hx j).1

theorem corollary9 (G : LocallyFinite R) (F : LocallyFinite (flip R))
    (acyclic : ∀ x, ¬ Relation.TransGen R x x)
    (w : ℕ → X → ℕ) (m : ∀ i, Measurable (w i))
    (h : ∀ x y z, R x y → R x z → y ≠ z →
      (∃ j, firstMove R (w j) x y) ∨ ∃ j, firstMove R (w j) x z) :
    ∃ u, Ranks R u :=
  theoremA_ca G F acyclic (corollary9_tests G w m h)

#print axioms theoremA
#print axioms common_witness
#print axioms corollary9

end SubexponentialRanks
