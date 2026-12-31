import Paper9.AFDefs
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Data.Set.Card

/-! §§4.1–4.2. A germ at x is represented by an ambient homeomorphism.
On clopen pieces any local move between distinct points can be extended
by the inverse on its range and the identity elsewhere. -/

open Set Filter Topology
noncomputable section
namespace Paper9.Germ

abbrev H (X : Type) [TopologicalSpace X] := X ≃ₜ X

variable {X : Type} [TopologicalSpace X]

structure Tame (X : Type) [TopologicalSpace X] where
  r : X → X → Prop
  eqv : Equivalence r
  closed : IsClosed {p : X × X | r p.1 p.2}
  fin : ∀ x, {y | r x y}.Finite
  bound : ∃ N : ℕ, ∀ x, {y | r x y}.ncard ≤ N
  move : ∀ x y, r x y → ∃ f : H X, f x = y ∧ ∀ z, r z (f z)

variable {E : Tame X} {s : Set X}

def Link (P : H X → X → Prop) (x y : X) := ∃ f : H X, P f x ∧ f x = y

structure Atlas (E : Tame X) (s : Set X) where
  has : H X → X → Prop
  ends : ∀ {f x}, has f x → x ∈ s ∧ f x ∈ s ∧ E.r x (f x)
  refl : ∀ {x}, x ∈ s → has (Homeomorph.refl X) x
  inv : ∀ {f x}, has f x → has f.symm (f x)
  comp : ∀ {f g x}, has f x → has g (f x) → has (f.trans g) x
  stable : ∀ {f x}, has f x → ∀ᶠ y in 𝓝 x, has f y
  germ : ∀ {f g : H X} {x}, has f x → f =ᶠ[𝓝 x] g → has g x
  unique : ∀ {f g x}, has f x → has g x → f x = g x → f =ᶠ[𝓝 x] g
  closed : IsClosed {p : X × X | Link has p.1 p.2}

namespace Atlas

variable (A : Atlas E s)
abbrev rel := Link A.has
def Full := ∀ x ∈ s, ∀ y ∈ s, E.r x y → A.rel x y

theorem mem {x y} (h : A.rel x y) : x ∈ s ∧ y ∈ s ∧ E.r x y := by
  obtain ⟨f,h,rfl⟩ := h
  exact A.ends h

theorem self {x} (h : x ∈ s) : A.rel x x := ⟨_,A.refl h,rfl⟩
theorem symm {x y} (h : A.rel x y) : A.rel y x := by
  obtain ⟨f,h,rfl⟩ := h
  exact ⟨_,A.inv h,f.symm_apply_apply x⟩
theorem trans {x y z} (h : A.rel x y) (k : A.rel y z) : A.rel x z := by
  obtain ⟨f,h,rfl⟩ := h
  obtain ⟨g,k,rfl⟩ := k
  exact ⟨_,A.comp h k,rfl⟩

theorem fixed {f x} (h : A.has f x) (eq : f x = x) :
    ∀ᶠ z in 𝓝 x, f z = z := A.unique h (A.refl (A.ends h).1) eq

end Atlas

def adjust (a f : H X) := (a.trans f).trans a.symm

def Compatible (A T : Atlas E s) (a : H X) : Prop :=
  (∀ x, E.r x (a x)) ∧ (∀ x ∉ s, a x = x) ∧
  ∀ {f x}, A.has f (a x) → T.has (adjust a f) x

def Common (E : Tame X) (s : Set X) : Prop :=
  ∀ {I : Type} [Finite I] (A : I → Atlas E s),
    ∃ T : Atlas E s, T.Full ∧ ∀ i, ∃ a : H X, Compatible (A i) T a

def slice (E : Tame X) (s : Set X) (x : X) := {y | y ∈ s ∧ E.r x y}
def Sat (E : Tame X) (s u : Set X) : Prop :=
  ∀ ⦃x⦄, x ∈ u → ∀ ⦃y⦄, y ∈ s → E.r x y → y ∈ u

end Paper9.Germ
