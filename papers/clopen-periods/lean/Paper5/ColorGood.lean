import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Interval.Finset.Nat

/-!
# Edge boundary and good sets (§11.2)

An oriented edge is recorded by its initial vertex and its right generator.
In particular a crossing edge is counted once from the specified side,
whether or not the generator is an involution.
-/

noncomputable section

namespace Paper5.Cayley

open scoped Classical
open Set

variable {Γ : Type*} [Group Γ] (S : Finset Γ)

/-- Ordered edges from `U` into an arbitrary set `P`. -/
def arcs (U : Finset Γ) (P : Set Γ) : Finset (Γ × Γ) :=
  (U ×ˢ S).filter fun e => e.1 * e.2 ∈ P

@[simp] theorem mem_arcs (U : Finset Γ) (P : Set Γ) (x s : Γ) :
    (x, s) ∈ arcs S U P ↔ (x ∈ U ∧ s ∈ S) ∧ x * s ∈ P := by
  simp [arcs]

def edges (U : Finset Γ) (P : Set Γ) : ℝ := (arcs S U P).card

def boundary (U : Finset Γ) : ℝ := edges S U (U : Set Γ)ᶜ

def spareBoundary (C : ℝ) (U : Finset Γ) (P : Set Γ) : ℝ :=
  C * boundary S U - 2 * C * edges S U P

/-- The inequality (28), also defined for infinite forbidden sets. -/
def Good (C l : ℝ) (P : Set Γ) : Prop :=
  ∀ U : Finset Γ, (∀ x ∈ U, x ∉ P) → l * U.card ≤ spareBoundary S C U P

theorem edges_nonneg (U : Finset Γ) (P : Set Γ) : 0 ≤ edges S U P := Nat.cast_nonneg _

theorem edges_le (U : Finset Γ) (P : Set Γ) : edges S U P ≤ (S.card : ℝ) * U.card := by
  have h : (arcs S U P).card ≤ S.card * U.card := by
    simpa [arcs, Finset.card_product, mul_comm] using Finset.card_filter_le (U ×ˢ S)
      (fun e => e.1 * e.2 ∈ P)
  unfold edges
  exact_mod_cast h

theorem edges_add_left (U V : Finset Γ) (P : Set Γ) (hd : Disjoint U V) :
    edges S (U ∪ V) P = edges S U P + edges S V P := by
  have h : arcs S (U ∪ V) P = arcs S U P ∪ arcs S V P := by
    ext ⟨x, s⟩
    simp only [mem_arcs, Finset.mem_union]
    tauto
  have d : Disjoint (arcs S U P) (arcs S V P) := by
    rw [Finset.disjoint_left]
    rintro ⟨x, s⟩ hx hv
    exact Finset.disjoint_left.mp hd ((mem_arcs _ _ _ _ _).mp hx).1.1
      ((mem_arcs _ _ _ _ _).mp hv).1.1
  simp only [edges, h, Finset.card_union_of_disjoint d, Nat.cast_add]

theorem edges_add_right (U : Finset Γ) (P Q : Set Γ) (hd : Disjoint P Q) :
    edges S U (P ∪ Q) = edges S U P + edges S U Q := by
  have h : arcs S U (P ∪ Q) = arcs S U P ∪ arcs S U Q := by
    ext ⟨x, s⟩
    simp only [mem_arcs, Finset.mem_union, Set.mem_union]
    tauto
  have d : Disjoint (arcs S U P) (arcs S U Q) := by
    rw [Finset.disjoint_left]
    rintro ⟨x, s⟩ hx hv
    exact Set.disjoint_left.mp hd ((mem_arcs _ _ _ _ _).mp hx).2
      ((mem_arcs _ _ _ _ _).mp hv).2
  simp only [edges, h, Finset.card_union_of_disjoint d, Nat.cast_add]

def flip (e : Γ × Γ) := (e.1 * e.2, e.2⁻¹)

@[simp] theorem flip_flip (e : Γ × Γ) : flip (flip e) = e := by
  simp [flip]

variable {S}

theorem flip_mem (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {U V : Finset Γ} {e : Γ × Γ}
    (he : e ∈ arcs S U V) : flip e ∈ arcs S V U := by
  obtain ⟨x, s⟩ := e
  rw [mem_arcs] at he
  exact (mem_arcs _ _ _ _ _).mpr ⟨⟨he.2, hsym s he.1.2⟩, by
    simpa only [mul_inv_cancel_right, Finset.mem_coe] using he.1.1⟩

theorem edges_comm (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (U V : Finset Γ) :
    edges S U V = edges S V U := by
  unfold edges
  congr 1
  exact Finset.card_nbij' flip flip (fun {_} h => flip_mem hsym h) (fun {_} h => flip_mem hsym h)
    (fun _ _ => flip_flip _) (fun _ _ => flip_flip _)

theorem boundary_union (hsym : ∀ s ∈ S, s⁻¹ ∈ S)
    (U V : Finset Γ) (hd : Disjoint U V) :
    boundary S (U ∪ V) = boundary S U + boundary S V - 2 * edges S U V := by
  have split (A B : Finset Γ) (d : Disjoint A B) :
      boundary S A = edges S A (↑(A ∪ B) : Set Γ)ᶜ + edges S A B := by
    have h : (A : Set Γ)ᶜ = (↑(A ∪ B) : Set Γ)ᶜ ∪ (B : Set Γ) := by
      ext x
      simp only [Finset.coe_union, mem_compl_iff, mem_union, Finset.mem_coe]
      have hh : x ∈ A → x ∉ B := fun ha => Finset.disjoint_left.mp d ha
      tauto
    unfold boundary
    rw [h, edges_add_right]
    exact Set.disjoint_left.mpr fun x hx hb => hx (Finset.mem_union_right _ hb)
  have h1 := split U V hd
  have h2 := split V U hd.symm
  rw [Finset.union_comm V U, edges_comm hsym V U] at h2
  rw [h1, h2, boundary, edges_add_left _ _ _ _ hd]
  ring

variable (S)

def energy (C l : ℝ) (A : Finset Γ) : ℝ := C * boundary S A - l * A.card

/-- Positive expansion bounds the cardinalities and the integer boundary
sizes throughout a sublevel set of the energy. -/
theorem exists_min_energy {C l η : ℝ} (hC : 0 ≤ C) (hl : l < C * η)
    (hexp : ∀ U : Finset Γ, η * U.card ≤ boundary S U) (B : Finset Γ) :
    ∃ A : Finset Γ, B ⊆ A ∧ ∀ V : Finset Γ, B ⊆ V → energy S C l A ≤ energy S C l V := by
  let b := energy S C l B
  obtain ⟨N, hN⟩ := exists_nat_ge (b / (C * η - l))
  let T := {U : Finset Γ | B ⊆ U ∧ energy S C l U ≤ b}
  have small (U : Finset Γ) (hU : U ∈ T) : U.card ≤ N := by
    have h1 : (C * η - l) * U.card ≤ b := by
      have h2 := mul_le_mul_of_nonneg_left (hexp U) hC
      have h3 := hU.2
      unfold energy at h3
      linarith
    have h4 := (le_div_iff₀' (sub_pos.mpr hl)).mpr h1
    exact_mod_cast h4.trans hN
  have hf : (energy S C l '' T).Finite := by
    let P := Set.Iic N ×ˢ Set.Iic (S.card * N)
    have hp : P.Finite := (Set.finite_Iic N).prod (Set.finite_Iic _)
    apply (hp.image (fun p : ℕ × ℕ => C * p.2 - l * p.1)).subset
    rintro _ ⟨U, hU, rfl⟩
    refine ⟨(U.card, (arcs S U (U : Set Γ)ᶜ).card), ⟨small U hU, ?_⟩, rfl⟩
    change (arcs S U (U : Set Γ)ᶜ).card ≤ S.card * N
    apply le_trans _ (Nat.mul_le_mul_left _ (small U hU))
    have := edges_le S U (U : Set Γ)ᶜ
    unfold edges at this
    exact_mod_cast this
  have hb : B ∈ T := ⟨Finset.Subset.refl _, le_rfl⟩
  obtain ⟨_, ⟨A, hA, rfl⟩, hmin⟩ := Set.exists_min_image _ id hf
    ⟨_, mem_image_of_mem _ hb⟩
  refine ⟨A, hA.1, fun V hV => ?_⟩
  by_cases ht : energy S C l V ≤ b
  · exact hmin _ (mem_image_of_mem _ (show V ∈ T from ⟨hV, ht⟩))
  · exact hA.2.trans (le_of_not_ge ht)

variable {S}

theorem energy_union (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (C l : ℝ)
    (U V : Finset Γ) (hd : Disjoint U V) :
    energy S C l (U ∪ V) =
      energy S C l V + spareBoundary S C U V - l * U.card := by
  unfold energy spareBoundary
  rw [boundary_union hsym U V hd, Finset.card_union_of_disjoint hd, Nat.cast_add]
  ring

theorem good_of_min_energy (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {C l : ℝ}
    {B A : Finset Γ} (hBA : B ⊆ A)
    (hmin : ∀ V : Finset Γ, B ⊆ V → energy S C l A ≤ energy S C l V) :
    Good S C l A := by
  intro U hU
  have hd : Disjoint U A := Finset.disjoint_left.mpr fun _ hx => hU _ hx
  have h := hmin (U ∪ A) (hBA.trans (Finset.subset_union_right))
  rw [energy_union hsym _ _ _ _ hd] at h
  linarith

/-- Lemma 14(a). -/
theorem good_superset (hsym : ∀ s ∈ S, s⁻¹ ∈ S) {C l η : ℝ}
    (hC : 0 ≤ C) (hl : l < C * η)
    (hexp : ∀ U : Finset Γ, η * U.card ≤ boundary S U) (B : Finset Γ) :
    ∃ A : Finset Γ, B ⊆ A ∧ Good S C l A := by
  obtain ⟨A, hA, hmin⟩ := exists_min_energy S hC hl hexp B
  exact ⟨A, hA, good_of_min_energy hsym hA hmin⟩

end Paper5.Cayley
