import Paper1.Descent
import Paper1.Corollary93
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Examples for Theorem 9.5

The hypotheses of Theorem 9.5 can be satisfied, and the conclusions have content.

1. The integers act on the 3-adic integers. The ordinary integers are the set `D`.
2. A nonamenable group acts on `X`, and the action is free on `D`. Then for each `m ≥ 2` the extension
   has a clopen decomposition into `m` copies. By Corollary 8.2 the space `D` has one, and part 2 of
   Theorem 9.5 lifts it.
3. The free group on two letters acts on its one-point compactification. So point 2 is not empty.
-/

namespace Paper1

open Topology TopologicalSpace

/-- Theorem 9.5 applies to the 3-adic integers and the ordinary integers. The extension has no clopen
perfect matching along the edges of `T x = x + 1`, although the 3-adic integers have an ordinary one. -/
theorem example_adic_extension : ∃ (Y : Type) (_ : TopologicalSpace Y)
    (_ : MulAction (Multiplicative ℤ) Y) (_ : ContinuousConstSMul (Multiplicative ℤ) Y)
    (π : Y → ℤ_[3]) (s : ordinaryIntegers → Y), IsFineExtension ordinaryIntegers π s ∧
      (∃ P : Set ℤ_[3], ∀ x, x ∈ P ↔ x ∉ (fun z => addOne • z) '' P) ∧
      ¬∃ P : Set Y, IsClopen P ∧ ∀ y, y ∈ P ↔ y ∉ (fun z => addOne • z) '' P := by
  obtain ⟨h1, h2, h3, h4⟩ := example96.{0}
  haveI : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
  obtain ⟨Y, t, a, c, π, s, h, _⟩ := theorem95 h1 h2
  haveI := h.compact
  exact ⟨Y, t, a, c, π, s, h, h3, h4 Y π s h.extension h.fibers⟩

/-! ### Decompositions of the extension -/

section Copies

universe u v

variable {Γ : Type u} {X : Type v} [Group Γ]

variable [MulAction Γ X] [TopologicalSpace X] [ContinuousConstSMul Γ X]

/-- **Paradoxical extensions** (end of Section 9.5). Let a countable nonamenable group act on a compact
metrizable zero-dimensional space `X`, and let `D` be a countable dense invariant subset on which the
action is free. Then the extension of Theorem 9.5, which has singleton fibers over `D`, has a clopen
decomposition into `m` copies for every `m ≥ 2`. By Corollary 8.2 the space `D` has a relatively clopen
decomposition. The two partitions are a finite system of equations, so part 2 of Theorem 9.5 gives a clopen
decomposition of the extension. -/
theorem example_compact_copies [Countable Γ] [CompactSpace X] [MetrizableSpace X]
    [ZeroDimensionalSpace X] {D : SubMulAction Γ X} (hDc : (D : Set X).Countable)
    (hD : Dense (D : Set X)) (hΓ : ¬IsAmenable Γ) (hfree : IsFreeAction Γ D) :
    IsExtension Γ (Fine.proj D) ∧ SingletonFibers (Fine.proj D) (Fine.lift D) ∧
      ∀ m, 2 ≤ m → ∃ (S : Finset Γ) (Q : Γ → Fin m → Set (Fine D)), IsDecomposition S Q ∧
        ∀ s j, IsClopen (Q s j) := by
  classical
  refine ⟨Fine.isExtension hD, Fine.singletonFibers, fun m hm => ?_⟩
  haveI : Countable D := hDc.to_subtype
  haveI : Fintype (Sheet (Fin m)) := inferInstanceAs (Fintype (Option (Fin m)))
  obtain ⟨S, _, _, h⟩ := corollary82_nonamenable.{u, v} hΓ hm
  obtain ⟨P, hP, hPc⟩ := h D hfree
  -- part 2 for the equations of the two partitions
  obtain ⟨Q, hQ, hs⟩ := (Fine.exists_clopen_solution_iff
    (Presentation.matchingSystem (fun _ : S × Fin m => (Sheet.source : Sheet (Fin m)))
      (fun i => Sheet.target i.2) fun i => (i.1 : Γ)) (c := fun _ => Set.univ) fun _ => isClopen_univ).2
    ⟨fun i => P i.1 i.2, fun i => hPc _ _, solves_iff_isCopies.2 (isDecomposition_iff_isCopies.1 hP)⟩
  let Q' : Γ → Fin m → Set (Fine D) := fun s j => {y | ∃ hs : s ∈ S, y ∈ Q (⟨s, hs⟩, j)}
  have hQ' : ∀ s (hs : s ∈ S) j, Q' s j = Q (⟨s, hs⟩, j) := fun s hs j =>
    Set.ext fun y => ⟨fun ⟨_, h⟩ => h, fun h => ⟨hs, h⟩⟩
  refine ⟨S, Q', isDecomposition_iff_isCopies.2 ?_, fun s j => ?_⟩
  · have e : (fun i : S × Fin m => Q' i.1 i.2) = Q := funext fun i => hQ' i.1 i.1.2 i.2
    rw [e]
    exact solves_iff_isCopies.1 hs
  · by_cases hs : s ∈ S
    · rw [hQ' s hs j]
      exact hQ _
    · have e : Q' s j = ∅ := Set.eq_empty_of_forall_notMem fun x ⟨h, _⟩ => hs h
      rw [e]
      exact isClopen_empty

end Copies

/-! ### The one-point compactification of the free group -/

/-- The constant map from the free group to a point. -/
def toPoint : FreeGroup Bool →[FreeGroup Bool] PUnit.{1} where
  toFun _ := PUnit.unit
  map_smul' _ _ := rfl

/-- The closure of the set of indicator functions of single elements of the free group. These functions
converge to zero, so this is the one-point compactification. -/
abbrev PointedGroup := CodeSpace toPoint fun _ : Unit => ({1} : Set (FreeGroup Bool))

/-- The points that come from the free group. -/
noncomputable def groupPoints : SubMulAction (FreeGroup Bool) PointedGroup where
  carrier := Set.range (CodeSpace.lift toPoint fun _ : Unit => ({1} : Set (FreeGroup Bool)))
  smul_mem' g := by
    rintro _ ⟨x, rfl⟩
    exact ⟨g • x, CodeSpace.lift_smul g x⟩

/-- The free group acts freely on these points. -/
theorem free_groupPoints : IsFreeAction (FreeGroup Bool) groupPoints := by
  rintro g ⟨_, x, rfl⟩ h
  have h1 : CodeSpace.lift toPoint (fun _ : Unit => ({1} : Set (FreeGroup Bool))) (g • x) =
      CodeSpace.lift toPoint (fun _ : Unit => ({1} : Set (FreeGroup Bool))) x :=
    (CodeSpace.lift_smul g x).trans (congrArg Subtype.val h)
  have h2 : (CodeSpace.lift toPoint (fun _ : Unit => ({1} : Set (FreeGroup Bool))) x).answer x () =
      true := (CodeSpace.answer_lift x () x).2 (inv_mul_cancel x)
  rw [← h1] at h2
  have h3 : x⁻¹ * (g * x) = 1 := (CodeSpace.answer_lift x () (g • x)).1 h2
  exact mul_eq_right.1 (inv_mul_eq_one.1 h3).symm

end Paper1
