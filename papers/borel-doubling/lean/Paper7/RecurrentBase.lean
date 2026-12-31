import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Instances.Discrete

/-! # Paper 7 §§5.1–5.2. Signed directions and stars

Use consecutive finite intervals of the free basis of the free group
on the naturals. A star records the directions of its arrows. Thus a
member of the arrival list occupies the reversed slot at this vertex.
The bit is a separate unrestricted coordinate. During the construction
all shifts use the same ambient group, and each stage tests only its
initial segment of generators.
-/

noncomputable section
open Set Function Classical
namespace Paper7.Recurrent

abbrev Γ := FreeGroup ℕ
abbrev Slot := ℕ × Bool
abbrev Word := List Slot

def edge (a : Slot) : Γ := FreeGroup.mk [a]
def rev (a : Slot) : Slot := (a.1,!a.2)

theorem edge_rev (a : Slot) : edge (rev a) = (edge a)⁻¹ := rfl

theorem word_surj : Surjective (FreeGroup.mk (α := ℕ)) := by
  rintro ⟨w⟩
  exact ⟨w,rfl⟩

instance groupCountable : Countable Γ := word_surj.countable
instance groupInfinite : Infinite Γ := Infinite.of_injective FreeGroup.of FreeGroup.of_injective

structure Star where
  out : Finset Slot
  inc : Finset Slot
  bit : Bool
  deriving DecidableEq

instance : TopologicalSpace Star := ⊥
instance : DiscreteTopology Star := ⟨rfl⟩
instance : Countable Star :=
  Function.Injective.countable (f :=  (fun s : Star => (s.out,s.inc,s.bit))) (by
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    rfl)

abbrev Raw := Γ × ℕ → Star
abbrev Patch := Finset (Word × ℕ)

/-- The target for a positive level is the restriction of an earlier
witness to a finite patch. No data of that witness outside the patch
are used in the cylinder test. -/
structure Rule where
  start : ℕ
  width : ℕ
  patch : Patch
  witness : Raw
  length : ℕ
  height : ℕ
  budget : ℕ

def Rule.stop (r : Rule) := r.start + r.width
def Rule.slots (r : Rule) : Finset Slot :=
  (Finset.range r.width).image (fun i => r.start + i) ×ˢ Finset.univ

@[simp] theorem Rule.mem_slots {r : Rule} {a : Slot} :
    a ∈ r.slots ↔ r.start ≤ a.1 ∧ a.1 < r.stop := by
  simp only [Rule.slots,Finset.mem_product,Finset.mem_image,Finset.mem_range,
    Finset.mem_univ,and_true,Rule.stop]
  constructor
  · rintro ⟨i,hi,e⟩
    omega
  · intro h
    exact ⟨a.1-r.start,by omega,by omega⟩

def Rule.target (r : Rule) (z : Raw) (v : Γ) : Prop :=
  ∀ p ∈ r.patch, z (v * FreeGroup.mk p.1,p.2) = r.witness (FreeGroup.mk p.1,p.2)

def Rule.older (r : Rule) (j : ℕ) : Prop :=
  ∀ p ∈ r.patch, p.2 < j ∧ ∀ a ∈ p.1, a.1 < r.start

def fits (r : Rule) (s : Star) : Prop := s.out ⊆ r.slots ∧ s.inc ⊆ r.slots

def counts (n j : ℕ) (s : Star) : Prop :=
  if j = 0 then s.out.card = n+1 ∧ s.inc.card = n else s.out.card = 1

/-- All rules for a single level, including blank steps and the target
condition tested at the head of a positive-level arrow. -/
structure Legal (n j : ℕ) (r : Rule) (z : Raw) : Prop where
  sizes : ∀ v, counts n j (z (v,j))
  valid : ∀ v, fits r (z (v,j))
  sep : ∀ v a, a ∈ (z (v,j)).out → rev a ∉ (z (v,j)).inc
  linked : ∀ v a, a ∈ (z (v,j)).out ↔ a ∈ (z (v * edge a,j)).inc
  landing : ∀ v, 0 < j → (z (v,j)).inc.Nonempty → r.target z v

abbrev Plan := ℕ → Rule
def Through (n : ℕ) (p : Plan) (j : ℕ) (z : Raw) := ∀ i < j, Legal n i (p i) z
def Limit (n : ℕ) (p : Plan) := {z : Raw | ∀ j, Legal n j (p j) z}
abbrev Space (n : ℕ) (p : Plan) := ↥(Limit n p)

def Before (b : ℕ) (w : Word) := ∀ a ∈ w, a.1 < b
def Previous (j b : ℕ) (p : Plan) : Prop :=
  ∀ i < j, (p i).stop ≤ b ∧ (p i).older i

/-- The older root component is tested on all words over its generators,
including unreduced words. -/
def Agrees (j b : ℕ) (z y : Raw) : Prop :=
  ∀ w : Word, Before b w → ∀ i < j, z (FreeGroup.mk w,i) = y (FreeGroup.mk w,i)

end Paper7.Recurrent
