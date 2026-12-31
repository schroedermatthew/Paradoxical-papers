import Paper7.ForestExpansion
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-!
# Paper 7, §13.3. Ordinary perfect matching

The finite neighbor inequalities give injections in each direction by
Hall's theorem. The relation-preserving Schröder–Bernstein theorem keeps
the bijection on the given edges. This argument asserts no regularity
of the matching.
-/

open SimpleGraph Finset Classical Function
namespace Paper7.Comeager

/-- A one-sided matching for a finite-neighborhood relation. -/
theorem injection_of_finite_hall {A B : Type} (R : A → B → Prop)
    (N : Finset A → Finset B)
    (mem : ∀ s y, y ∈ N s ↔ ∃ x ∈ s, R x y)
    (hall : ∀ s, s.card ≤ (N s).card) :
    ∃ f : A → B, Injective f ∧ ∀ x, R x (f x) := by
  have single (x y) : y ∈ N {x} ↔ R x y := by simp [mem]
  have test (s : Finset A) : s.card ≤ (s.biUnion fun x => N {x}).card := by
    have eq : (s.biUnion fun x => N {x}) = N s := by
      ext y
      simp only [mem_biUnion,single,mem s]
    rw [eq]
    exact hall s
  obtain ⟨f,inj,h⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (fun x => N {x})).mp test
  exact ⟨f,inj,fun x => (single _ _).mp (h x)⟩

/-- Both sides may be infinite. Each finite set must have at least its
own cardinality in neighbors on the opposite side. -/
theorem matching_of_finite_hall {A B : Type} (R : A → B → Prop)
    (L : Finset A → Finset B) (U : Finset B → Finset A)
    (left : ∀ s y, y ∈ L s ↔ ∃ x ∈ s, R x y)
    (right : ∀ s x, x ∈ U s ↔ ∃ y ∈ s, R x y)
    (hl : ∀ s, s.card ≤ (L s).card) (hr : ∀ s, s.card ≤ (U s).card) :
    ∃ f : A ≃ B, ∀ x, R x (f x) := by
  obtain ⟨f,hf,a⟩ := injection_of_finite_hall R L left hl
  obtain ⟨g,hg,b⟩ := injection_of_finite_hall (flip R) U right hr
  obtain ⟨k,hk,h⟩ := Function.Embedding.schroeder_bernstein_of_rel hf hg R a b
  exact ⟨Equiv.ofBijective k hk,h⟩

/-- A perfect matching between two tagged copies and one copy of a
regular forest of degree at least five, using single edges. -/
theorem forest_matching {V : Type} (G : SimpleGraph V) [G.LocallyFinite] {q : ℕ}
    (h : G.IsAcyclic) (reg : G.IsRegularOfDegree q) (hq : 5 ≤ q) :
    ∃ f : Bool × V ≃ V, ∀ p, G.Adj p.2 (f p) := by
  obtain ⟨left,right⟩ := tagged_expansion G h reg hq
  exact matching_of_finite_hall (fun p y => G.Adj p.2 y) (fromLeft G) (fromRight G)
    (fun _ _ => left_iff G) (fun _ _ => right_iff G)
    (fun s => by have := left s; omega) (fun s => by have := right s; omega)

end Paper7.Comeager
