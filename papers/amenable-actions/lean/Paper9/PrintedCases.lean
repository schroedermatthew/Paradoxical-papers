import Paper9.CutTheorems
import Paper9.WorldFinal
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! §§2–3 and 10, specializations to the two settings of §2.1.
The representatives on any common finite set of sheets include
all types. In each pair the Borel assertion comes first. -/

open Set TopologicalSpace
namespace Paper9.Printed
open Cut

/-- Theorem A on every finite set of sheets. -/
theorem theoremA {G X : Type} [Group G] [Countable G] [MeasurableSpace X]
    [StandardBorelSpace X] [MulAction G X] [MeasurableConstSMul G X] (a : Amenable G)
    (I : Type) [Finite I] [MeasurableSpace I] [MeasurableSingletonClass I] :
    AlmostUnperforated (G × Equiv.Perm I) (MeasurableSet : Set (X × I) → Prop) :=
  Paper9.theoremA a I

/-- Theorem B(a) for compact Hausdorff zero-dimensional spaces. -/
theorem theoremBa {G X : Type} [Group G] [Countable G] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [ZeroDimensionalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (a : Amenable G)
    (I : Type) [Finite I] [TopologicalSpace I] [DiscreteTopology I] :
    Unperforated (G × Equiv.Perm I) (X × I) :=
  Paper9.theoremBa a I

/-- Lemma 1 with m = n + 1. -/
theorem lemma1 :
    (∀ (G X : Type) [Group G] [Countable G] [MeasurableSpace X] [StandardBorelSpace X]
      [MulAction G X] [MeasurableConstSMul G X]
      (I : Type) [Finite I] [MeasurableSpace I] [MeasurableSingletonClass I]
      (A B : Set (X × I)), MeasurableSet A → MeasurableSet B → ∀ n : ℕ,
      Packs (G × Equiv.Perm I) MeasurableSet A B (n+1) n →
      ∃ R ⊆ B, MeasurableSet R ∧
        Packs (G × Equiv.Perm I) MeasurableSet A (B \ R) (n+1) (n+1) ∧
        Packs (G × Equiv.Perm I) MeasurableSet B R 1 (2*(n+1)-1)) ∧
    (∀ (G X : Type) [Group G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [ZeroDimensionalSpace X] [MulAction G X] [ContinuousConstSMul G X]
      (I : Type) [Finite I] [TopologicalSpace I] [DiscreteTopology I]
      (A B : Set (X × I)), IsClopen A → IsClopen B → ∀ n : ℕ,
      Fits (G × Equiv.Perm I) A B (n+1) n →
      ∃ R ⊆ B, IsClopen R ∧ Fits (G × Equiv.Perm I) A (B \ R) (n+1) (n+1) ∧
        Fits (G × Equiv.Perm I) B R 1 (2*(n+1)-1)) := by
  constructor
  · intro G X _ _ _ _ _ _ I _ _ _ A B ha hb n j
    exact Law.reserve measurable_law ha hb j
  · intro G X _ _ _ _ _ _ _ I _ _ _ A B ha hb n j
    exact Cut.lemma1 ha hb j

/-- Lemma 2 for a positive number of rounds. -/
theorem lemma2 :
    (∀ (G X : Type) [Group G] [Countable G] [MeasurableSpace X] [StandardBorelSpace X]
      [MulAction G X] [MeasurableConstSMul G X]
      (I : Type) [Finite I] [MeasurableSpace I] [MeasurableSingletonClass I]
      (A D : Set (X × I)), MeasurableSet A → MeasurableSet D → ∀ m : ℕ,
      Packs (G × Equiv.Perm I) MeasurableSet A D m m → ∀ q : ℕ, 1 ≤ q →
      ∃ U ⊆ A, MeasurableSet U ∧
        Packs (G × Equiv.Perm I) MeasurableSet (A \ U) D 1 1 ∧
        Packs (G × Equiv.Perm I) MeasurableSet U A ((q+1)*m) m) ∧
    (∀ (G X : Type) [Group G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [ZeroDimensionalSpace X] [MulAction G X] [ContinuousConstSMul G X]
      (I : Type) [Finite I] [TopologicalSpace I] [DiscreteTopology I]
      (A D : Set (X × I)), IsClopen A → IsClopen D → ∀ m : ℕ,
      Fits (G × Equiv.Perm I) A D m m → ∀ q : ℕ, 1 ≤ q →
      ∃ U ⊆ A, IsClopen U ∧ Fits (G × Equiv.Perm I) (A \ U) D 1 1 ∧
        Fits (G × Equiv.Perm I) U A ((q+1)*m) m) := by
  constructor
  · intro G X _ _ _ _ _ _ I _ _ _ A D ha hd m k q _
    exact Law.few measurable_law ha hd k q
  · intro G X _ _ _ _ _ _ _ I _ _ _ A D ha hd m k q _
    exact Cut.lemma2 ha hd k q

/-- Proposition 3. For a fixed action assume the test on all types
and conclude comparison on all types, in each setting. -/
theorem proposition3 :
    (∀ (G X : Type) [Group G] [Countable G] [MeasurableSpace X] [StandardBorelSpace X]
      [MulAction G X] [MeasurableConstSMul G X],
      (∀ (I : Type) [Finite I] [MeasurableSpace I] [MeasurableSingletonClass I],
        Test32 (G × Equiv.Perm I) (MeasurableSet : Set (X × I) → Prop)) →
      ∀ (I : Type) [Finite I] [MeasurableSpace I] [MeasurableSingletonClass I],
        AlmostUnperforated (G × Equiv.Perm I) (MeasurableSet : Set (X × I) → Prop)) ∧
    (∀ (G X : Type) [Group G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
      [ZeroDimensionalSpace X] [MulAction G X] [ContinuousConstSMul G X],
      (∀ (I : Type) [Finite I] [TopologicalSpace I] [DiscreteTopology I],
        ThreeTwo (G × Equiv.Perm I) (X × I)) →
      ∀ (I : Type) [Finite I] [TopologicalSpace I] [DiscreteTopology I],
        Unperforated (G × Equiv.Perm I) (X × I)) := by
  constructor
  · intro G X _ _ _ _ _ _ h I _ _ _
    exact Law.proposition3 measurable_law (h I)
  · intro G X _ _ _ _ _ _ _ h I _ _ _
    exact Cut.proposition3 (h I)

/-- Lemma 4. Each image point is one of the images of the given three copies. -/
theorem lemma4 {G X : Type} [Group G] [Countable G] [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction G X] [MeasurableConstSMul G X] (a : Amenable G)
    {E F : Set X} (e : MeasurableSet E) (f : MeasurableSet F)
    (p : Chart G MeasurableSet E F (Fin 3) (Fin 2)) :
    ∃ q : Chart G MeasurableSet E F (Fin 1) (Fin 1),
      ∀ x ∈ E, ∃ i : Fin 3, (q.step 0 x).1 • x = (p.step i x).1 • x := by
  obtain ⟨q,sel⟩ := Cut.lemma4 a measurable_law e f p
  refine ⟨q,fun x _ => ?_⟩
  obtain ⟨i,eq⟩ := sel x
  exact ⟨i,congrArg (fun g : G => g • x) eq⟩

/-- The Borel implication in Theorem H, forgetting the additional
uniform size estimate for the finite classes. -/
theorem theoremH_weiss (h : UniversalCase.One) (G X : Type) [Group G] [Countable G]
    [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X] [MeasurableConstSMul G X]
    (a : Amenable G) :
    ∃ R : ℕ → X → X → Prop, (∀ n, Equivalence (R n)) ∧
      (∀ n, MeasurableSet {p : X × X | R n p.1 p.2}) ∧
      (∀ n x, {y | R n x y}.Finite) ∧
      (∀ n x y, R n x y → R (n+1) x y) ∧
      ∀ x y, (∃ g : G, g • x = y) ↔ ∃ n, R n x y := by
  have : MeasurableSpace.CountablySeparated X :=
    MeasurableSpace.countablySeparated_of_separatesPoints
  obtain ⟨R,eq,m,fin,inc,all⟩ := Paper9.theoremH_weiss h G X a
  exact ⟨R,eq,m,fun n x => (fin n x).1,inc,all⟩


/-- §2.1 and Lemma 1 when the target has no rows. The input is a
map on its actual domain, so it needs no instruction off the source.
The reserve is the whole target, with identity motions. -/
theorem no_rows {G X : Type} [Group G] [MulAction G X] {C : Set X → Prop}
    (law : Law G C) {A B : Set X} (hb : C B) {m : ℕ} (pos : 0 < m)
    (f : (↥A × Fin m) → (↥B × Fin 0)) :
    A = ∅ ∧ ∃ R ⊆ B, C R ∧ Packs G C A (B \ R) 1 1 ∧ Packs G C B R 1 1 := by
  have a : A = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
    Fin.elim0 (f (⟨x,hx⟩,⟨0,pos⟩)).2
  have ident (D E : Set X) (sub : D ⊆ E) : Packs G C D E 1 1 := by
    refine ⟨⟨fun _ _ => (1,0),fun _ => ⟨?_,?_⟩,?_,?_⟩⟩
    · exact (finite_singleton _).subset (by rintro _ ⟨x,rfl⟩; exact rfl)
    · intro v
      by_cases h : ((1 : G),(0 : Fin 1)) = v
      · simpa [h] using law.all
      simpa [h] using law.compl law.all
    · intro _ x hx
      simpa using sub hx
    · intro i j x y _ _ _ e
      exact ⟨Subsingleton.elim _ _,by simpa using e⟩
  exact ⟨a,B,Subset.rfl,hb,ident _ _ (by simp [a]),ident _ _ Subset.rfl⟩

end Paper9.Printed
