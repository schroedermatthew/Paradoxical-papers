import Paper7.MeetingNetwork
import Paper7.MeetingLimit

/-! # Paper 7, Lemma 5. Successive meetings

The single probability space, physical inputs and common laws are given
by Meetings, enumerate, preceding and law. The last statement is the
limit in §14.2. The group shifts used in the proof need no invariance
hypothesis on the edge coloring or the selector.
-/

noncomputable section
open Function Set Classical MeasureTheory Filter Topology Paper7.Layer Paper7.Threshold
namespace Paper7.TreeGame
variable {n : ℕ} [NeZero n] {p : EdgeField n} {g t : X n → Palette n} {d : X n → ℕ}

theorem successive_meetings (R : Propagation p g t d) :
    ∃ (Y : Set (Label n)) (μ : Measure Y), IsProbabilityMeasure μ ∧
      Nonempty (Meetings μ p g t) := by
  obtain ⟨L⟩ := build_levels R
  exact L.assemble R

theorem lemma5 (R : Propagation p g t d) :
    ∃ (Y : Set (Label n)) (μ : Measure Y) (M : Meetings μ p g t),
      IsProbabilityMeasure μ ∧
      (∀ k x, GoodEdge p g (t (M.vertex k x)) (M.vertex (k+1) x)) ∧
      (∀ k x, 0 < M.amount k x → 0 < M.amount (k+1) x) ∧
      Tendsto (fun k => μ {x | 0 < M.amount k x}) atTop (𝓝 1) := by
  obtain ⟨Y,μ,prob,⟨M⟩⟩ := successive_meetings R
  exact ⟨Y,μ,M,prob,M.selected_good R,M.persist R,M.positive_limit R⟩

end Paper7.TreeGame
