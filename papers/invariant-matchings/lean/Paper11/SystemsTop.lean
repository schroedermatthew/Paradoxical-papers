import Paper11.Systems
import Mathlib.Topology.Clopen
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Data.Set.Finite.List

/-!
# Paper 11: openness of the absence of short cycles (proof of Lemma 5)

The active sets are clopen and the involutions are continuous. Then every walk is a homeomorphism. For a family of systems that depends
continuously on a parameter, the set of parameters with a closed walk of a given word is closed, because the space is compact. So the
absence of short cycles is an open condition.
-/

namespace Paper11

open Set Function

namespace Sys

variable {I J X : Type*} [TopologicalSpace X]

/-- The active sets are clopen, and the involutions are continuous. -/
structure Top (M : Sys I X) : Prop where
  clopen : ∀ i, IsClopen (M.act i)
  cont : ∀ i, Continuous (M.t i)

variable {M : Sys I X}

theorem Top.continuous_go (h : M.Top) (w : List I) : Continuous (M.go w) := by
  induction w with
  | nil => exact continuous_id
  | cons i w ih => exact ih.comp (h.cont i)

theorem Top.isClopen_ok (h : M.Top) (w : List I) : IsClopen {x | M.Ok w x} := by
  induction w with
  | nil => exact isClopen_univ
  | cons i w ih => exact (h.clopen i).inter (ih.preimage (h.cont i))

/-- A walk as a homeomorphism of the space. -/
def Top.goHomeo (h : M.Top) (w : List I) : X ≃ₜ X :=
  ⟨⟨M.go w, M.go w.reverse, go_reverse_go w, go_go_reverse w⟩, h.continuous_go w, h.continuous_go w.reverse⟩

@[simp] theorem Top.goHomeo_apply (h : M.Top) (w : List I) (x : X) : h.goHomeo w x = M.go w x := rfl

/-- A family of systems with fixed active sets that depends continuously on a parameter. -/
structure IsFamily {Θ : Type*} [TopologicalSpace Θ] (M : Θ → Sys I X) : Prop where
  act_eq : ∀ θ θ' i, (M θ).act i = (M θ').act i
  clopen : ∀ θ i, IsClopen ((M θ).act i)
  cont : ∀ i, Continuous fun p : Θ × X => (M p.1).t i p.2

section Family

variable {Θ : Type*} [TopologicalSpace Θ] {M : Θ → Sys I X}

theorem IsFamily.top (h : IsFamily M) (θ : Θ) : (M θ).Top := ⟨h.clopen θ, fun i => (h.cont i).comp (Continuous.prodMk_right θ)⟩

theorem IsFamily.continuous_go (h : IsFamily M) (w : List I) : Continuous fun p : Θ × X => (M p.1).go w p.2 := by
  induction w with
  | nil => exact continuous_snd
  | cons i w ih => exact ih.comp (continuous_fst.prodMk (h.cont i))

theorem IsFamily.isClosed_ok (h : IsFamily M) (w : List I) : IsClosed {p : Θ × X | (M p.1).Ok w p.2} := by
  induction w with
  | nil => exact isClosed_univ
  | cons i w ih =>
    have h1 : {p : Θ × X | (M p.1).Ok (i :: w) p.2} =
        {p : Θ × X | p.2 ∈ (M p.1).act i} ∩ (fun p : Θ × X => (p.1, (M p.1).t i p.2)) ⁻¹' {p : Θ × X | (M p.1).Ok w p.2} := rfl
    rw [h1]
    refine IsClosed.inter ?_ (ih.preimage (continuous_fst.prodMk (h.cont i)))
    rcases isEmpty_or_nonempty Θ with hΘ | ⟨⟨θ⟩⟩
    · have : IsEmpty (Θ × X) := ⟨fun p => hΘ.elim p.1⟩
      exact isClosed_discrete _
    · have h2 : {p : Θ × X | p.2 ∈ (M p.1).act i} = Prod.snd ⁻¹' (M θ).act i := ext fun p => by
        rw [mem_ofPred_eq, h.act_eq p.1 θ]; rfl
      rw [h2]
      exact (h.clopen θ i).1.preimage continuous_snd

/-- The parameters for which some walk with the word `w` from a compact set `K` ends in a closed relation. -/
theorem IsFamily.isClosed_exists (h : IsFamily M) (w : List I) [CompactSpace X] {S : Set (X × X)} (hS : IsClosed S) :
    IsClosed {θ | ∃ x, (M θ).Ok w x ∧ (x, (M θ).go w x) ∈ S} := by
  have h1 : IsClosed {p : Θ × X | (M p.1).Ok w p.2 ∧ (p.2, (M p.1).go w p.2) ∈ S} :=
    (h.isClosed_ok w).inter (hS.preimage (continuous_snd.prodMk (h.continuous_go w)))
  have h2 := isClosedMap_fst_of_compactSpace _ h1
  convert h2 using 1
  ext θ
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨(θ, x), hx, rfl⟩
  · rintro ⟨⟨θ', x⟩, hx, rfl⟩
    exact ⟨x, hx⟩

/-- There are finitely many words of bounded length. -/
theorem finite_words [Finite I] (n : ℕ) : {w : List I | w.length ≤ n}.Finite := List.finite_length_le I n

/-- For a fixed length the absence of closed reduced walks is an open condition. -/
theorem IsFamily.isOpen_noCyc [Finite I] [CompactSpace X] [T2Space X] (h : IsFamily M) (n : ℕ) : IsOpen {θ | (M θ).NoCyc n} := by
  have h1 : {θ | (M θ).NoCyc n} = ⋂ w ∈ {w : List I | w.length ≤ n}, {θ | w ≠ [] → Red w → ¬∃ x, (M θ).Ok w x ∧ (x, (M θ).go w x) ∈ diagonal X} := by
    ext θ
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h w hl hw hr ⟨x, hx, he⟩ => h w hw hl hr x hx he.symm, fun h w hw hl hr x hx he => h w hl hw hr ⟨x, hx, he.symm⟩⟩
  rw [h1]
  refine (finite_words n).isOpen_biInter fun w _ => ?_
  by_cases hw : w ≠ [] ∧ Red w
  · have h2 : {θ | w ≠ [] → Red w → ¬∃ x, (M θ).Ok w x ∧ (x, (M θ).go w x) ∈ diagonal X} =
        {θ | ∃ x, (M θ).Ok w x ∧ (x, (M θ).go w x) ∈ diagonal X}ᶜ := ext fun θ => ⟨fun h => h hw.1 hw.2, fun h _ _ => h⟩
    rw [h2]
    exact (h.isClosed_exists w isClosed_diagonal).isOpen_compl
  · have h2 : {θ | w ≠ [] → Red w → ¬∃ x, (M θ).Ok w x ∧ (x, (M θ).go w x) ∈ diagonal X} = univ :=
      eq_univ_of_forall fun θ h1 h2 => absurd ⟨h1, h2⟩ hw
    rw [h2]
    exact isOpen_univ

end Family

end Sys

end Paper11
