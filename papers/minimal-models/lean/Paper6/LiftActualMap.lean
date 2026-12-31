import Paper6.BoardMap
import Paper6.LiftActualBridge
import Paper6.LiftActualRows

/-! # The map from the space of ends to the finite projection (§10.2)

The source uses the disjoint union over retained copies and layers.
The values in the projection are exactly the chosen flags, labels and
the corrected finite rows. -/

noncomputable section
namespace Paper6.Lift
open scoped Paper5.Grove
open Classical Finset Paper5.Exterior Paper5.Reduction Paper5.Reduction.Shapes
open Paper6.Flow Paper6.Board

variable {Γ B : Type} [Group Γ] [TopologicalSpace B] [MulAction Γ B]
  [ContinuousConstSMul Γ B] {m n ℓ h N : ℕ}
  (A : Graph Γ B n ℓ) (d : Basis Γ m) (q : ℕ)
  (D : Proper (d.S ∪ A.T.image Inv.inv)) {big : 6 < n-ℓ} {room : (ℓ:ℝ)+2 ≤ (h:ℝ)}
  {J : ℕ → Shape Γ} {E : ℕ → Set B} {w : ℕ → (rules A d q).space}
  {t : ℕ → Test Γ B} {X : SubMulAction Γ (rules A d q).space}
  (u : Chosen (setupII A d q D big room) J E w t N)
  {I : Rows} [Fintype I]
  (v : Partial (A.pullback u.base u.eqv) d (height I) q)
  (count : v.Counts D (fixed_sub A d) (arrow_sub A d) h)
  (size : q = 2*h+4) (slots : q+2*h+4 ≤ m+3)
  (p : ∀ c, v.p c = target q c.2)
  (reg : ∀ c, v.P c = u.region (ix c.1.val))
  (data : ∀ j s z, v.old j s z = (u.pre (ix j.val) z 1 s).val)

local notation "R" => v.residual count size slots

include p reg data in
theorem solves_corrected (j : I) (z : (R).Omega) :
    u.Solves (ix j.val) ((R).proj z) (v.row count size slots j z) := by
  refine solves_of_keeps A d q D u.toInput (ix j.val) _ _
    (v.row_legal count size slots p j z) ?_
  intro a s e
  rw [← data j]
  exact v.row_keeps count size slots j z a s (by rw [reg]; exact e)

include p reg data in
/-- §10.2. All visible slots on the finite stage and the equivariance of
the assignment from the chosen ends. -/
theorem map_of_ends (fill : Filler (setupII A d q D big room))
    (stage : (X : Set (rules A d q).space) = (setupII A d q D big room).stage J E w N) :
    ∃ a : C((R).Omega,model X I), (∀ (g : Γ) z, a (g • z) = g • a z) ∧
      ∀ z, (a z).val = (((R).proj z,u.flags ((R).proj z)),u.c ((R).proj z),
        fun j => v.row count size slots j z) :=
  u.map_values (transportII A d q D big room) fill stage I (R).proj (R).proj_smul
    (v.row count size slots) (v.row_shift count size slots)
    (solves_corrected A d q D u v count size slots p reg data)

end Paper6.Lift
