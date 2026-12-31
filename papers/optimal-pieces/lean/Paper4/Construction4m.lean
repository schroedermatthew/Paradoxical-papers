import Paper4.Lemma6
import Paper4.DoubleSolution
import Paper4.LowerBounds

/-!
# Paper 4: the construction with `4m - 2` pieces and Theorem 1 in dimension at least five
-/

namespace Paper4

open Metric

/-- **The upper bound `4m - 2`.** In every dimension `n ≥ 3` there are `4m - 2` rational motions that solve the problem for the
rational ball with clopen pieces and for the open and the closed real ball. -/
theorem doubleSolution_four_mul_sub_two {n m : ℕ} {r : ℝ} (hn : 3 ≤ n) (hm : 2 ≤ m) (hr : 0 < r)
    (hsph : ∀ x ∈ ratPoints (Fin n), ‖x‖ ≠ r) : DoubleSolution n m (4 * m - 2) r := by
  obtain ⟨S, hS, hQ⟩ := RotationData.exists_good hn
  exact hS.doubleSolution hQ hr hsph hm

/-- **The statement of Theorem 1** for one dimension `n` and one number `m` of copies.

* For every open or closed ball the least number of pieces with the property of Baire is `pieceNumber n m`, for every group of
  isometries that contains the orientation-preserving motions (for example for all isometries).
* For every rational ball `{x ∈ ℚⁿ : ‖x‖ < r}` with no rational point on its sphere the least number of clopen pieces is
  `pieceNumber n m`, for every group of isometries that contains the rational orientation-preserving motions. -/
def OptimalCounts (n m : ℕ) : Prop :=
  (∀ (c : EuclideanSpace ℝ (Fin n)) (a : ℝ), 0 < a → ∀ B : Set (EuclideanSpace ℝ (Fin n)),
    B = ball c a ∨ B = closedBall c a →
      ∀ Γ : Subgroup (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)),
        directMotions (EuclideanSpace ℝ (Fin n)) ≤ Γ → minPieces Γ B BaireMeasurableSet m = pieceNumber n m) ∧
  ∀ r : ℝ, 0 < r → (∀ x ∈ ratPoints (Fin n), ‖x‖ ≠ r) →
    ∀ Γ : Subgroup (EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n)), ratMotions n ≤ Γ →
      minPieces Γ (ratBall n r) (fun C => IsClopen ((↑) ⁻¹' C : Set (ratBall n r))) m = pieceNumber n m

/-- The lower bounds and a solution with the right number of pieces give Theorem 1. -/
theorem optimalCounts_of_doubleSolution {n m : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m)
    (h : ∀ r : ℝ, 0 < r → (∀ x ∈ ratPoints (Fin n), ‖x‖ ≠ r) → DoubleSolution n m (pieceNumber n m) r) :
    OptimalCounts n m := by
  constructor
  · intro c a ha B hB Γ hΓ
    obtain ⟨r, hr, hsph⟩ := exists_radius n
    refine le_antisymm ((minPieces_mono_group hΓ).trans ((h r hr hsph).real hr c ha hB)) ?_
    refine le_trans ?_ minPieces_le_of_subgroup
    rcases hB with rfl | rfl
    · exact lower_bound_real hn hm c ha subset_rfl ball_subset_closedBall
    · exact lower_bound_real hn hm c ha ball_subset_closedBall subset_rfl
  · intro r hr hsph Γ hΓ
    refine le_antisymm ((minPieces_mono_group hΓ).trans (h r hr hsph).rational) ?_
    exact (lower_bound_rational hn hm hr).trans minPieces_le_of_subgroup

/-- **Theorem 1 in dimension at least five.** -/
theorem optimalCounts_of_five_le {n m : ℕ} (hn : 5 ≤ n) (hm : 2 ≤ m) : OptimalCounts n m := by
  refine optimalCounts_of_doubleSolution (by omega) hm fun r hr hsph => ?_
  have h1 : pieceNumber n m = 4 * m - 2 := by
    rw [pieceNumber, if_neg (by omega), if_neg (by omega)]
  rw [h1]
  exact doubleSolution_four_mul_sub_two (by omega) hm hr hsph

/-- **Theorem 1 for two copies: six pieces in every dimension.** -/
theorem optimalCounts_two {n : ℕ} (hn : 3 ≤ n) : OptimalCounts n 2 := by
  refine optimalCounts_of_doubleSolution hn le_rfl fun r hr hsph => ?_
  have h1 : pieceNumber n 2 = 4 * 2 - 2 := by
    rw [pieceNumber]
    split_ifs <;> rfl
  rw [h1]
  exact doubleSolution_four_mul_sub_two hn le_rfl hr hsph

end Paper4
