import Paper4.RationalMotions

/-!
# Paper 4: examples and remarks in Sections 1 and 2
-/

namespace Paper4

open MeasureTheory Set Topology Metric

/-- **Section 1.1, separated targets.** If two targets are more than `2 r` apart, then the image of a subset of a ball of radius `r`
under an isometry does not meet both. -/
theorem not_meet_both {E : Type*} [PseudoMetricSpace E] {c : E} {r : ℝ} {P B₁ B₂ : Set E} (hP : P ⊆ closedBall c r) (s : E ≃ᵢ E)
    (h : ∀ x ∈ B₁, ∀ y ∈ B₂, 2 * r < dist x y) : ¬((s '' P ∩ B₁).Nonempty ∧ (s '' P ∩ B₂).Nonempty) := by
  rintro ⟨⟨_, ⟨x, hx, rfl⟩, h1⟩, _, ⟨y, hy, rfl⟩, h2⟩
  have h3 := h _ h1 _ h2
  rw [s.dist_eq] at h3
  have h4 := dist_triangle_right x y c
  have h5 := mem_closedBall.1 (hP hx)
  have h6 := mem_closedBall.1 (hP hy)
  linarith

/-- **Section 1.2, the example `r² = √2`.** There is no rational point on this sphere. -/
theorem sphere_sqrt_two {n : ℕ} {r : ℝ} (hr : r ^ 2 = Real.sqrt 2) : ∀ x ∈ ratPoints (Fin n), ‖x‖ ≠ r := by
  intro x hx e
  obtain ⟨q, hq⟩ := ratPoints_norm_sq hx
  rw [e, hr] at hq
  exact irrational_sqrt_two ⟨q, hq.symm⟩

/-- **Section 1.2, the rational ball is clopen** if no rational point has norm `r`. -/
theorem isClopen_ratBall {n : ℕ} {r : ℝ} (h : ∀ x ∈ ratPoints (Fin n), ‖x‖ ≠ r) :
    IsClopen {x : ratPoints (Fin n) | ‖(x : EuclideanSpace ℝ (Fin n))‖ < r} := isClopen_trace_sphere h

/-- **The end of Section 2.2.** An open set contains open dense subsets with as little volume as we like. -/
theorem exists_dense_small_volume {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsOpen S) (hn : 0 < n) {ε : ENNReal}
    (hε : 0 < ε) : ∃ O ⊆ S, IsOpen O ∧ S ⊆ closure O ∧ volume O < ε := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  haveI : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  obtain ⟨D, hD, hD'⟩ := TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin n))
  have h1 : volume (S ∩ D) < ε := by
    rw [(hD.mono inter_subset_right).measure_zero volume]
    exact hε
  obtain ⟨O, hO, hO', hO''⟩ := (S ∩ D).exists_isOpen_lt_of_lt ε h1
  refine ⟨O ∩ S, inter_subset_right, hO'.inter hS, ?_, (measure_mono inter_subset_left).trans_lt hO''⟩
  exact (hD'.open_subset_closure_inter hS).trans (closure_mono fun x hx => ⟨hO hx, hx.1⟩)

end Paper4
