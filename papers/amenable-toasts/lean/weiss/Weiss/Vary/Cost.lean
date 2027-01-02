import FOne.Bill
import FOne.Global

/-! # Varying binary tests

A chart packs the tests used at one point into `m` slots. Angles, radii and edge
coefficients are indexed by the common names. We charge the packed names
and an additional common block of size `m`. The latter keeps the log weight
comparison available on every edge, even across disjoint charts.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset Real
open FOne (ind Tests Vec moment trigger levy Skew Cell hood)

namespace Weiss.Vary

variable {V : Type*} {m L : ℕ}

structure Chart (m L : ℕ) where
  val : Tests L
  place : Fin m ↪ Fin L
  covers : ∀ i b, val i b → i ∈ Set.range place

instance : CoeFun (Chart m L) (fun _ => Tests L) := ⟨Chart.val⟩

namespace Chart

/-- The first `m` names. The embedding witnesses `m ≤ L`, so this set
is definitionally the same for every chart of the given sizes. -/
def core (A : Chart m L) : Finset (Fin L) :=
  univ.image (Fin.castLEEmb (show m ≤ L by
    simpa using Fintype.card_le_of_injective A.place A.place.injective))

def live (A : Chart m L) := A.core ∪ univ.image A.place

theorem card_core (A : Chart m L) : A.core.card = m := by
  unfold core
  rw [card_image_of_injective _ (Fin.castLEEmb _).injective, card_univ, Fintype.card_fin]

theorem card_live (A : Chart m L) : A.live.card ≤ 2 * m := by
  apply (card_union_le _ _).trans
  rw [card_core, card_image_of_injective _ A.place.injective, card_univ, Fintype.card_fin, two_mul]

theorem core_live (A : Chart m L) : A.core ⊆ A.live := subset_union_left

theorem mem_live {A : Chart m L} {i : Fin L} {b : Bool} (h : A i b) : i ∈ A.live := by
  obtain ⟨j, rfl⟩ := A.covers i b h
  exact mem_union_right _ (mem_image_of_mem A.place (mem_univ j))

/-- Reindex a sum supported on the local chart. -/
theorem pack (A : Chart m L) (f : Fin L → ℝ)
    (hz : ∀ i, (∀ b, ¬A i b) → f i = 0) :
    (∑ i, f i) = ∑ j, f (A.place j) := by
  rw [← sum_image (f := f) A.place.injective.injOn]
  exact (sum_subset (subset_univ _) fun i _ hi => hz i fun b h => hi (by
    obtain ⟨j, rfl⟩ := A.covers i b h
    exact mem_image_of_mem A.place (mem_univ j))).symm

theorem live_sum (A : Chart m L) {f : Fin L → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hon : ∀ i, f i ≤ t) (hoff : ∀ i, i ∉ A.live → f i = 0) :
    (∑ i, f i) ≤ 2 * (m : ℝ) * t := by
  rw [← sum_subset (subset_univ A.live) (fun i _ hi => hoff i hi)]
  refine (sum_le_sum (s := A.live) (fun i _ => hon i)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast A.card_live) ht

end Chart

def heat (n : ℕ) (A : Chart m L) (u : Vec L) : ℝ :=
  ∑ b : Bool, ∑ j ∈ range n, moment A.val u b (j+1) ^ 2 / m

def slope (n : ℕ) (A : Chart m L) (u : Vec L) (i : Fin L) : ℝ :=
  ∑ b : Bool, ∑ j ∈ range n,
    2 * moment A.val u b (j+1) *
      (-(ind (A i b) * ((j : ℝ)+1) * sin (((j : ℝ)+1) * u i))) / m

def curve (n : ℕ) (A : Chart m L) (u : Vec L) (i : Fin L) : ℝ :=
  ∑ b : Bool, ∑ j ∈ range n,
    (2 * (ind (A i b) * ((j : ℝ)+1) * sin (((j : ℝ)+1) * u i))^2 -
     2 * moment A.val u b (j+1) * ind (A i b) * ((j : ℝ)+1)^2 * cos (((j : ℝ)+1) * u i)) / m

theorem heat_nonneg (n : ℕ) (A : Chart m L) (u : Vec L) : 0 ≤ heat n A u :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

/-- Delete just the edges crossing the live set of the name. This preserves
all loops and symmetry. The inactive side of the cut is charged zero. -/
def thin (N : V → Finset V) (A : V → Chart m L) (i : Fin L) (x : V) : Finset V :=
  (N x).filter fun y => i ∈ (A x).live ↔ i ∈ (A y).live

def kernel (P : ℝ) (N : V → Finset V) (A : V → Chart m L) (u r : V → Vec L)
    (a : V → V → Vec L) (x y : V) (i : Fin L) : ℝ :=
  if i ∈ (A x).live then FOne.kernel P (thin N A i) u r a x y i else 0

def bill (P : ℝ) (N : V → Finset V) (ext : V → Vec L) (A : V → Chart m L)
    (u r : V → Vec L) (a : V → V → Vec L) (x : V) (i : Fin L) : ℝ :=
  if i ∈ (A x).live then FOne.bill P (thin N A i) ext u r a x i else 0

def cost (n : ℕ) (P : ℝ) (N : V → Finset V) (ext : V → Vec L) (A : V → Chart m L)
    (u r : V → Vec L) (a : V → V → Vec L) (x : V) : ℝ :=
  heat n (A x) (u x) + ∑ i, bill P N ext A u r a x i

def total {G X : Type*} [Group G] [MulAction G X] (n : ℕ) (P : ℝ) (S : Finset G)
    (A : X → Chart m L) (u r : X → Vec L) (a : X → X → Vec L) (x : X) : ℝ :=
  cost n P (hood S) (fun _ _ => 0) A u r a x

def CellStep.{v} (n m L : ℕ) (P : ℝ) (b : ℕ) : Prop :=
  ∀ {V : Type v} [Fintype V] (N : V → Finset V) (ext : V → Vec L)
    (bd : V → Prop) (A : V → Chart m L) (u r : V → Vec L) (a : V → V → Vec L)
    (s : ℝ), Cell P N ext bd → Skew a → (∀ x i, 0 ≤ u x i ∧ u x i ≤ Real.pi) →
    (∀ x, cost n P N ext A u r a x ≤ P * m) →
    0 < s → s * ((b : ℝ) + 1) ≤ (m : ℝ) / (100 * P) →
    ∃ (u' r' : V → Vec L) (a' : V → V → Vec L),
      Skew a' ∧ (∀ x i, 0 ≤ u' x i ∧ u' x i ≤ Real.pi) ∧
      (∀ x, bd x → u' x = u x) ∧
      ∀ x, cost n P N ext A u' r' a' x ≤
        max (cost n P N ext A u r a x) (trigger P m) - s * levy b (bd x) + s / 4

end Weiss.Vary
