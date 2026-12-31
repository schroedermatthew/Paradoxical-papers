import Paper7.MeetingScoreChoice
import Paper7.MeetingLemma

/-!
# Paper 7, §15. The obstruction for bounded scores

The score of a selected output uses its physical color and the vertex
at which the arrow arrives. Translating the selected path enumerates
all the inputs at that same vertex and preserves the score law.
-/

noncomputable section
open Function Set Classical MeasureTheory Filter Topology Paper7.Layer Paper7.Threshold
open Paper7.Arrays.Example (Γ)
namespace Paper7.TreeGame

variable {n : ℕ} [NeZero n]

theorem Meetings.no_scores {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : EdgeField n} {g t : X n → Palette n} {d : X n → ℕ}
    (M : Meetings μ p g t) (P : Propagation p g t d)
    (R : ℕ) (score : Palette n → X n → ℕ) (ms : ∀ i, Measurable (score i))
    (pos : ∀ x i, i ∈ (star x).inc → (0 < score i x ↔ 0 < p i x))
    (cap : ∀ x i, i ∈ (star x).inc → score i x ≤ R)
    (step : ∀ x k, 1 ≤ k → k ≤ R → (∀ i ∈ (star x).inc, k ≤ score i x) →
      ∃ i ∈ (star x).out, k+1 ≤ score i (turn i x))
    (best : ∀ x i, i ∈ (star x).out → score i (turn i x) ≤ score (t x) (turn (t x) x)) :
    False := by
  let out := fun k x => score (t (M.vertex k x)) (M.vertex (k+1) x)
  let tag : Fin n ≃ Cyclic n := (ZMod.finEquiv n).toEquiv.trans Multiplicative.ofAdd
  let input := fun k x i => out k (M.move k (tag i) x)
  have mo (k) : Measurable (out k) := by
    have mt : Measurable t := measurable_to_countable' P.borel
    have h : Measurable (fun u : Palette n × X n => score u.1 u.2) :=
      measurable_from_prod_countable_right ms
    exact h.comp ((mt.comp (M.borel k)).prodMk (M.borel (k+1)))
  have inc (k x) : t (M.vertex k x) ∈ (star (M.vertex (k+1) x)).inc := by
    rw [← M.step,← linked]
    exact P.outgoing _
  apply Scores.escalation_impossible (μ := μ) R out input
  · intro k i j
    have h : MeasurableSet {x | out k x ≤ j} := measurableSet_le (mo k) measurable_const
    exact (M.preserves k (tag i)).measure_preimage h.nullMeasurableSet
  · have e (k) : {x | out k x = 0} = {x | ¬0 < M.amount k x} := by
      ext x
      simpa [out,Meetings.amount] using not_congr (pos _ _ (inc k x))
    simp only [e]
    exact M.failure_limit P
  · exact fun k x => cap _ _ (inc k x)
  · intro k x r hr hR enough
    have full : ∀ i ∈ (star (M.vertex (k+1) x)).inc, r ≤ score i (M.vertex (k+1) x) := by
      intro i hi
      obtain ⟨b,rfl⟩ := (M.inputs k x i).mp hi
      obtain ⟨a,rfl⟩ := tag.surjective b
      have h := enough a
      unfold input out at h
      rw [M.same] at h
      exact h
    obtain ⟨i,hi,h⟩ := step _ r hr hR full
    have le := h.trans (best _ _ hi)
    rw [M.step] at le
    exact le

/-- A complete set of omissions and its unit divergence are incompatible
with any bounded Borel score satisfying the local promotion rule. -/
theorem score_impossible (hn : 2 ≤ n) {f : X n → X n} (hf : Measurable f)
    (hi : Injective f) (S : Finset (Γ n)) (move : ∀ x, ∃ a ∈ S, a • x = f x)
    (h : Barrier.Complete turn (range f)ᶜ) (p : EdgeField n) (hp : ∀ i, Measurable (p i))
    (hd : ∀ x, div p x = if x ∈ range f then 0 else 1)
    (R : ℕ) (score : Palette n → X n → ℕ) (ms : ∀ i, Measurable (score i))
    (pos : ∀ x i, i ∈ (star x).inc → (0 < score i x ↔ 0 < p i x))
    (cap : ∀ x i, i ∈ (star x).inc → score i x ≤ R)
    (step : ∀ x k, 1 ≤ k → k ≤ R → (∀ i ∈ (star x).inc, k ≤ score i x) →
      ∃ i ∈ (star x).out, k+1 ≤ score i (turn i x)) : False := by
  obtain ⟨g,t,P,best⟩ := scored_propagation hn hf hi S move h p hp hd score ms pos
  obtain ⟨Y,μ,prob,⟨M⟩⟩ := successive_meetings P
  exact M.no_scores P R score ms pos cap step best

end Paper7.TreeGame
