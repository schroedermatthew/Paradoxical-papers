import Paper2.CycleCharts
import Paper2.Selection
import Paper2.Direction
import Paper2.Bits

namespace Paper2.Marks.Moves
variable {P I : Type*} {d : ℕ} [MeasurableSpace P] [MeasurableSpace.CountablySeparated P]
  [Finite I] [MeasurableSpace I] [MeasurableSingletonClass I] [Nonempty I]
  (M : Moves I P d)

/-- Lemma A.1 on countably separated types with a reduced return in
each component. No measurable choice of initial witnesses is required. -/
theorem direction_of_returns (bit : P → Bool)
    (h : ∀ x, ∃ w, HasReducedReturn M.total (walk M.total w x)) :
    ∃ b : P → I, Measurable b ∧ (∀ x, x ∈ M.dom (b x)) ∧
      (∀ x, b (M.nextPoint b x) ≠ b x) ∧
      (∀ x, ∃ n p : ℕ, 0 < p ∧ ∀ k ≥ n, (M.nextPoint b)^[k+p] x = (M.nextPoint b)^[k] x) ∧
      ∀ x, EdgeGame.EventuallyPeriodic (fun i => bit ((M.nextPoint b)^[i] x)) := by
  obtain ⟨C,hC⟩ := exists_cycle_charts M.measurable_total M.inv_total
  obtain ⟨a,ha,hs⟩ := Chart.cycles C
  have reach : ∀ x, ∃ w, walk M.total w x ∈ Chart.locus C := by
    apply Chart.hits_locus
    intro x
    obtain ⟨w,hw⟩ := h x
    obtain ⟨u,hu⟩ := hw.reaches_cycle M.inv_total
    exact ⟨u ++ w,by rw [walk_append]; exact (hC _).mp hu⟩
  have legal (x : P) (hx : x ∈ Chart.locus C) : x ∈ M.dom (a x) := by
    by_contra he
    apply (hs x hx).2.1
    simp [total,he]
  obtain ⟨b,hb,_,hl,hr,hp⟩ := M.extend_cycles _ (Chart.locus_measurable C)
    a ha legal (fun x hx => (hs x hx).1) (fun x hx => (hs x hx).2.1)
      (fun x hx => (hs x hx).2.2) reach
  exact ⟨b,hb,hl,hr,hp,fun x => EdgeGame.read_periodic bit (hp x)⟩

end Paper2.Marks.Moves
