import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Data.Fintype.Pi

/-! # §§1–2. Countable Borel relations, their finite stages and the bound problems

The input from [K, Theorem 18.10] is a sequence of Borel maps listing
each class. Repetitions do not matter. We number coordinates from zero.
-/

noncomputable section
open Set Filter Function
open scoped Classical
namespace OccasionalBounds

abbrev Seq := ℕ → ℕ
abbrev Hist := Σ n : ℕ, Fin n → ℕ

variable {X : Type} [MeasurableSpace X] {E : Setoid X}

/-- A Borel enumeration, with the point itself placed first. -/
structure Listing (E : Setoid X) where
  atIndex : X → ℕ → X
  first : ∀ x, atIndex x 0 = x
  borel : ∀ n, Measurable (fun x => atIndex x n)
  range_eq : ∀ x, range (atIndex x) = {y | E.r x y}

namespace Listing
variable (D : Listing E)

theorem related (x : X) (n : ℕ) : E.r x (D.atIndex x n) := by
  change D.atIndex x n ∈ {y | E.r x y}
  rw [← D.range_eq]
  exact mem_range_self n

include D in
theorem locate {x y : X} (h : E.r x y) : ∃ n, D.atIndex x n = y := by
  change y ∈ range (D.atIndex x)
  rwa [D.range_eq]

include D

theorem all {Y : Type} [MeasurableSpace Y] {f : Y → X} {p : Y → X → Prop}
    (hf : Measurable f) (hp : ∀ g : Y → X, Measurable g → Measurable fun y => p y (g y)) :
    Measurable fun y => ∀ x, E.r (f y) x → p y x := by
  have e : (fun y => ∀ x, E.r (f y) x → p y x) = fun y => ∀ i, p y (D.atIndex (f y) i) := by
    funext y
    apply propext
    exact ⟨fun h i => h _ (D.related _ _),fun h x hx => by
      obtain ⟨i,rfl⟩ := D.locate hx
      exact h i⟩
  rw [e]
  exact Measurable.forall fun i => hp _ ((D.borel i).comp hf)

theorem some {Y : Type} [MeasurableSpace Y] {f : Y → X} {p : Y → X → Prop}
    (hf : Measurable f) (hp : ∀ g : Y → X, Measurable g → Measurable fun y => p y (g y)) :
    Measurable fun y => ∃ x, E.r (f y) x ∧ p y x := by
  have e : (fun y => ∃ x, E.r (f y) x ∧ p y x) = fun y => ∃ i, p y (D.atIndex (f y) i) := by
    funext y
    apply propext
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨i,rfl⟩ := D.locate hx
      exact ⟨i,h⟩
    · rintro ⟨i,h⟩
      exact ⟨_,D.related _ _,h⟩
  rw [e]
  exact Measurable.exists fun i => hp _ ((D.borel i).comp hf)

theorem measurable [MeasurableEq X] : Measurable fun z : X × X => E.r z.1 z.2 := by
  have e : (fun z : X × X => E.r z.1 z.2) = fun z => ∃ i, D.atIndex z.1 i = z.2 := by
    funext z
    exact propext ⟨D.locate,fun ⟨i,h⟩ => h ▸ D.related z.1 i⟩
  rw [e]
  exact Measurable.exists fun i => ((D.borel i).comp measurable_fst).eq measurable_snd
end Listing

/-- A finite-class Borel equivalence relation. -/
structure Part (X : Type) [MeasurableSpace X] extends Setoid X where
  test : Measurable fun z : X × X => r z.1 z.2
  fin : ∀ x, {y | r x y}.Finite

def discrete (X : Type) [MeasurableSpace X] [MeasurableEq X] : Part X where
  r := Eq
  iseqv := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  test := measurable_fst.eq measurable_snd
  fin x := (finite_singleton x).subset (fun _ h => Eq.symm h)

structure Chain (X : Type) [MeasurableSpace X] where
  stage : ℕ → Part X
  step : ∀ n x y, (stage n).r x y → (stage (n+1)).r x y

theorem Chain.later (H : Chain X) {x y : X} {n m : ℕ} (hle : n ≤ m)
    (h : (H.stage n).r x y) : (H.stage m).r x y := by
  induction m,hle using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact H.step m x y ih

def Hyperfinite (E : Setoid X) : Prop :=
  ∃ H : Chain X, ∀ x y, E.r x y ↔ ∃ n, (H.stage n).r x y

def OnDomain (E : Setoid X) (s : X → Prop) : Prop :=
  Measurable s ∧ ∃ H : Chain X, ∀ x, s x → ∀ y, E.r x y ↔ ∃ n, (H.stage n).r x y

def Sat (E : Setoid X) (p : X → Prop) (x : X) := ∃ y, E.r x y ∧ p y

def Coherent (E : Setoid X) (b : X → Seq) :=
  Measurable b ∧ ∀ x y, E.r x y → b x =ᶠ[atTop] b y

def Beats (v w : Seq) : Prop := ¬ ∀ᶠ n in atTop, v n ≤ w n

def NonDomination (E : Setoid X) : Prop :=
  ∀ f : ℕ → X → Seq, (∀ i, Measurable (f i)) →
    (∀ x y, E.r x y → range (fun i => f i x) = range (fun i => f i y)) →
    ∃ b, Coherent E b ∧ ∀ x i, Beats (b x) (f i x)

def Bounded (E : Setoid X) : Prop :=
  ∀ f : X → Seq, Measurable f → ∃ b, Coherent E b ∧ ∀ x, ∀ᶠ n in atTop, f x n ≤ b x n

def IncreasingUnion (E : Setoid X) : Prop :=
  ∃ L : ℕ → Setoid X, (∀ n, Hyperfinite (L n)) ∧
    (∀ n x y, (L n).r x y → (L (n+1)).r x y) ∧
    ∀ x y, E.r x y ↔ ∃ n, (L n).r x y

end OccasionalBounds
