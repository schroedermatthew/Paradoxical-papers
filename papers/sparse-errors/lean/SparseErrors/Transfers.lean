import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max

/-! Sections 1 and 4.1. Finite transfer sums, with one move per ordered pair. -/

namespace SparseErrors
open scoped Classical Pointwise

variable {G X : Type*} [Group G] [MulAction G X]

/-- The pointwise requirements of (2). The images index distinct points, even
    with stabilizers. No measurability or rationality is needed for counting. -/
structure IsTransfer (L : Finset G) (C A : Set X) (h : ℕ) (m : X → X → ℝ) : Prop where
  positive : 0 < h
  subset : C ⊆ A
  nonneg : ∀ z y, 0 ≤ m z y
  support : ∀ z y, m z y ≠ 0 → z ∈ C ∧ y ∈ A ∧ ∃ l ∈ L, l • z = y
  row : ∀ z, ∑ y ∈ L.image (fun l => l • z), m z y = if z ∈ C then 1 else 0
  col : ∀ y, ∑ z ∈ L.image (fun l => l⁻¹ • y), m z y ≤ (if y ∈ A then 1 else 0) / h

/-- First in the fixed enumeration of the moves taking the same value under f. -/
def First {Y : Type*} (L : Finset G) (f : G → Y) (l : G) : Prop :=
  ∀ k ∈ L, f k = f l → L.toList.idxOf l ≤ L.toList.idxOf k

omit [Group G] in
/-- The first moves enumerate the image without repetition. -/
theorem sum_first {Y : Type*} (L : Finset G) (f : G → Y) (w : Y → ℝ) :
    (∑ l ∈ L, if First L f l then w (f l) else 0) = ∑ y ∈ L.image f, w y := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun l _ => f l) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun l hl => Finset.mem_image_of_mem f (Finset.mem_filter.mp hl).1
  · intro a ha b hb hab
    obtain ⟨ha, hfa⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb, hfb⟩ := Finset.mem_filter.mp hb
    exact (List.idxOf_inj (Finset.mem_toList.mpr ha)).mp
      (le_antisymm (hfa b hb hab.symm) (hfb a ha hab))
  · intro y hy
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (L.filter (fun k => f k = f l))
      (fun k => L.toList.idxOf k) ⟨l, Finset.mem_filter.mpr ⟨hl, rfl⟩⟩
    obtain ⟨hk, heq⟩ := Finset.mem_filter.mp hk
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, fun i hi hi' =>
      hmin i (Finset.mem_filter.mpr ⟨hi, hi'.trans heq⟩)⟩, heq⟩

/-- The amount assigned to the move l at the source z in (8). -/
noncomputable def share (L : Finset G) (m : X → X → ℝ) (l : G) (z : X) : ℝ :=
  if First L (fun k => k • z) l then m z (l • z) else 0

variable {L : Finset G} {C A : Set X} {h : ℕ} {m : X → X → ℝ}

/-- A first move viewed from its recipient is also the first inverse preimage. -/
theorem first_inverse (L : Finset G) (l : G) (y : X) :
    First L (fun k => k • (l⁻¹ • y)) l ↔ First L (fun k => k⁻¹ • y) l := by
  simp only [First, smul_inv_smul, inv_smul_eq_iff, eq_comm (a := y)]

theorem IsTransfer.share_nonneg (t : IsTransfer L C A h m) (l : G) (z : X) :
    0 ≤ share L m l z := by
  unfold share
  split
  · exact t.nonneg ..
  · exact le_rfl

/-- Equation (8), outgoing mass. -/
theorem IsTransfer.outgoing (t : IsTransfer L C A h m) (z : X) :
    ∑ l ∈ L, share L m l z = if z ∈ C then 1 else 0 :=
  (sum_first L (fun l => l • z) (m z)).trans (t.row z)

/-- Equation (8), incoming mass. -/
theorem IsTransfer.incoming (t : IsTransfer L C A h m) (y : X) :
    ∑ l ∈ L, share L m l (l⁻¹ • y) ≤ (if y ∈ A then 1 else 0) / h := by
  refine le_trans (le_of_eq ?_) (t.col y)
  rw [← sum_first L (fun k => k⁻¹ • y) (fun z => m z y)]
  apply Finset.sum_congr rfl
  intro l _
  simp only [share, first_inverse, smul_inv_smul]

/-- The number of sampled indices whose images lie in C. -/
noncomputable def visits {Y : Type*} (C : Set X) (B : Finset Y) (z : Y → X) : ℕ :=
  (B.filter fun b => z b ∈ C).card

theorem visits_eq_sum {Y : Type*} (C : Set X) (B : Finset Y) (z : Y → X) :
    (visits C B z : ℝ) = ∑ b ∈ B, if z b ∈ C then (1 : ℝ) else 0 := by
  rw [← Finset.sum_filter]
  simp [visits]

/-- Section 4.1 with an equivariant sample map. Each move reindexes the
    sample bijectively onto its translate, which is contained in L • B. -/
theorem IsTransfer.count {Y : Type*} [MulAction G Y] (t : IsTransfer L C A h m)
    (B : Finset Y) (z : Y → X) (hz : ∀ (l : G) b, z (l • b) = l • z b) :
    h * visits C B z ≤ visits A (L • B) z := by
  have hh : (0 : ℝ) < h := Nat.cast_pos.mpr t.positive
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, mul_comm, ← le_div_iff₀ hh,
    visits_eq_sum, visits_eq_sum]
  simp_rw [← t.outgoing]
  rw [Finset.sum_comm, Finset.sum_div]
  calc
    _ = ∑ l ∈ L, ∑ u ∈ B.image (fun b => l • b), share L m l (l⁻¹ • z u) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_image (MulAction.injective l).injOn]
      simp only [hz, inv_smul_smul]
    _ ≤ ∑ l ∈ L, ∑ u ∈ L • B, share L m l (l⁻¹ • z u) := by
      apply Finset.sum_le_sum
      intro l hl
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => t.share_nonneg ..)
      intro u hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.smul_mem_smul hl hb
    _ ≤ _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun u _ => t.incoming (z u)

/-- Equation (1) from (2), counting distinct points in the enlarged set. -/
theorem IsTransfer.expansion (t : IsTransfer L C A h m) (Y : Finset X) (hY : ↑Y ⊆ C) :
    h * Y.card ≤ ((L • Y).filter (· ∈ A)).card := by
  have h' : Y.filter (fun y => id y ∈ C) = Y :=
    Finset.filter_true_of_mem (fun _ hy => hY hy)
  have hc := t.count Y id (fun _ _ => rfl)
  unfold visits at hc
  rw [h'] at hc
  exact hc

/-- Lemma 3, equation (7). The sample counts elements of G, including all
    repetitions of the same orbit point. No freeness assumption is made. -/
theorem lemma3 (t : IsTransfer L C A h m) (B : Finset G) (x : X) :
    h * visits C B (fun g => g • x) ≤ visits A (L * B) (fun u => u • x) :=
  t.count B (fun g => g • x) (fun l g => mul_smul l g x)

end SparseErrors
