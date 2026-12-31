import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Filter.AtTopBot.Finite

/-! # §§3–4. Borel partitions and word balls for an action with stabilizers -/

noncomputable section
namespace FiniteSeries
open Set Filter
open scoped Classical

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

/-- The closed balls of integral word length in the acting subgroup.
Elements not in any ball are allowed at an intermediate stage. -/
structure Balls (G : Type) [Group G] where
  B : ℕ → Finset G
  one : ∀ n, 1 ∈ B n
  mono : Monotone B
  inv : ∀ {n} {g : G}, g ∈ B n → g⁻¹ ∈ B n
  mul : ∀ {m n} {g h : G}, g ∈ B m → h ∈ B n → g*h ∈ B (m+n)

structure Part (X : Type) [MeasurableSpace X] extends Setoid X where
  test : Measurable fun p : X × X => r p.1 p.2

namespace Balls
variable (D : Balls G)

def Near (n : ℕ) (x y : X) := ∃ g ∈ D.B n, g • x = y

omit [MeasurableSpace X] in
theorem refl (n : ℕ) (x : X) : D.Near n x x := ⟨1,D.one n,one_smul _ x⟩

variable {D} {n m : ℕ} {x y z : X}

omit [MeasurableSpace X] in
theorem Near.symm (h : D.Near n x y) : D.Near n y x := by
  obtain ⟨g,hg,rfl⟩ := h
  exact ⟨_,D.inv hg,inv_smul_smul g x⟩

omit [MeasurableSpace X] in
theorem Near.mono (h : D.Near n x y) (l : n ≤ m) : D.Near m x y := by
  obtain ⟨g,hg,rfl⟩ := h
  exact ⟨_,D.mono l hg,rfl⟩

omit [MeasurableSpace X] in
theorem Near.trans (h : D.Near n x y) (e : D.Near m y z) : D.Near (n+m) x z := by
  obtain ⟨g,hg,rfl⟩ := h
  obtain ⟨k,hk,rfl⟩ := e
  rw [Nat.add_comm]
  exact ⟨_,D.mul hk hg,mul_smul k g x⟩

variable (D)

def Bounded (R : Part X) (s : ℕ) : Prop := ∀ x y, R.r x y → D.Near s x y

def cells (R : Part X) (s : ℕ) (x : X) : Finset (Quotient R.toSetoid) :=
  (D.B s).image fun g => Quotient.mk R.toSetoid (g • x)

/-- A single overlap bound for all radii. -/
def Overlap (X : Type) [MulAction G X] [MeasurableSpace X] (m : ℕ) :=
  ∀ a : ℕ, ∃ (R : Part X) (s : ℕ), D.Bounded R s ∧ ∀ x, (D.cells R a x).card ≤ m

end Balls

/-- Borel selection of the first piece of a finite cover. -/
theorem first_piece {m : ℕ} (U : Fin m → X → Prop) (b : ∀ i, Measurable (U i))
    (c : ∀ x, ∃ i, U i x) :
    ∃ f : X → Fin m, (∀ i, Measurable fun x => f x = i) ∧
      (∀ x, U (f x) x) ∧ ∀ x i, U i x → f x ≤ i := by
  have e (x) : ∃ n, ∃ i : Fin m, U i x ∧ i.val = n := by
    obtain ⟨i,h⟩ := c x
    exact ⟨_,i,h,rfl⟩
  choose f hf he using fun x => Nat.find_spec (e x)
  have least (x) (i) (h : U i x) : f x ≤ i := by
    change (f x).val ≤ i.val
    rw [he]
    exact Nat.find_min' (e x) ⟨i,h,rfl⟩
  refine ⟨f,?_,hf,least⟩
  intro i
  have iff (x) : f x = i ↔ U i x ∧ ∀ j, U j x → i ≤ j := by
    constructor
    · rintro rfl
      exact ⟨hf _,least _⟩
    · exact fun h => le_antisymm (least _ _ h.1) (h.2 _ (hf _))
  simp_rw [iff]
  exact (b _).and (Measurable.forall fun j => (b j).imp measurable_const)

end FiniteSeries
