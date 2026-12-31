import Paper6.BoardModels
import Paper6.LiftActualParameters
import Paper6.LiftActualCoefficient
import Paper6.LiftActualReserve
import Paper6.LiftActualBitSpace
import Paper6.LiftActualPath

/-! # Case II of Theorems B and A (§§4–8, 10)

Apply the finite tests and the Borel filling procedure to exactly the
same equations and finite-stage recursion. The free subgroup and the
approximations are the ones supplied by the common-base theorem. -/

noncomputable section
namespace Paper6.Lift
open Classical Finset Paper1 Paper5 Paper5.Exterior Paper5.Reduction
open TopologicalSpace Paper6.Board

variable {Γ W : Type} [Group Γ] [Countable Γ] [Infinite Γ]
  [TopologicalSpace W] [CompactSpace W] [MetrizableSpace W] [ZeroDimensionalSpace W]
  [MulAction Γ W] [ContinuousConstSMul Γ W]
  (H : Subgroup Γ) (B : SubMulAction Γ W) (S : ℕ → SubMulAction Γ W)
  (cl : ∀ n, IsClosed (S n : Set W)) (dec : ∀ n, (S (n+1) : Set W) ⊆ S n)
  (lim : (B : Set W) = ⋂ n, (S n : Set W))
  (cant : IsCantor B) (hf : IsFreeAction Γ B) (minimal : MulAction.IsMinimal Γ B)
  (none : ¬HasInvariantProbability Γ B)
  (amen : ExactGroup.{0,0} Γ → TopologicallyAmenable Γ B) (inf : period Γ B = 0)
  (change : ∀ n, Base.FiniteChanges Γ (S n))

include cl dec lim cant hf minimal none amen inf change

theorem assembled (p : Parameters H B) : FamilyModels Γ ∧ Simultaneous Γ := by
  let _ : IsCantor B := cant
  let _ : MulAction.IsMinimal Γ B := minimal
  have room : (p.ℓ:ℝ) + 2 ≤ (p.h:ℝ) := by
    rw [p.chosen]
    push_cast
    linarith
  let _ : Nonempty (rules p.A p.d p.q).space :=
    start p.A p.d p.q p.D (fixed_sub p.A p.d) (arrow_sub p.A p.d) p.large
  refine build_models hf none amen inf (transportII p.A p.d p.q p.D p.big room)
    (movesII p.A p.d p.q p.D p.big room) (fillerII p.A p.d p.q p.D p.big room p.large)
    (row_period p.A p.d p.q) ?_
  intro J E w t N X hist stage I _ _
  exact testII p.A p.d p.q p.D p.large p.size p.slots S cl dec lim change inf hf stage hist I

/-- The left branch of the common-base dichotomy. No input concerning
marks, row spaces, forest ranks or stage test maps remains. -/
theorem caseII (φ : FreeGroup Bool →* Γ) (inj : Function.Injective φ) (eq : H = φ.range)
    (noH : ¬HasInvariantProbability H B) : FamilyModels Γ ∧ Simultaneous Γ := by
  let _ : IsCantor B := cant
  let _ : ContinuousConstSMul H B := ⟨fun g => continuous_const_smul g.val⟩
  obtain ⟨p⟩ := parameters H φ inj eq noH
  exact assembled H B S cl dec lim cant hf minimal none amen inf change p

end Paper6.Lift
