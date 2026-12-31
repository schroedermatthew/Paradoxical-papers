import Paper7.BinaryCountsMeeting
import Paper7.MeetingBinary
import Paper7.MeetingScoreChoice

/-! # Paper 7, §15.5. Two fifths from normalized traversal counts -/

noncomputable section
open Paper7.Threshold Function Set Classical
open Paper7.Arrays.Example (Γ)
namespace Paper7.TreeGame

/-- The center is allowed to depend on the depth. The root x is fixed
before that choice and the finite set counts distinct rooted types. -/
theorem binary_counts {f : X 2 → X 2} (hf : Measurable f) (hi : Injective f)
    (S : Finset (Γ 2)) (move : ∀ x, ∃ a ∈ S, a • x = f x)
    (h : Barrier.Complete turn (range f)ᶜ) (D : ShortData f False) (C : Clean D) :
    ∃ x : X 2, ∀ r : ℕ, ∃ (a : Γ 2) (A : Finset (X 2)),
      (2 * 2^r + 4) / 5 ≤ A.card ∧ ∀ y ∈ A, BinaryBelow r (a • x) y ∧ D.BinaryMarked y := by
  obtain ⟨g,t,P,best⟩ := scored_propagation (by decide) hf hi S move h D.p D.meas_p
    D.divergence (fun i x => (D.arrival i x).score) D.measurable_binary_score
    (fun x i _ => D.binary_score_pos i x)
  let load := fun x => D.arrival (t x) (turn (t x) x)
  let mark := fun x => decide (D.BinaryMarked x)
  have pos (x) : 0 < (load x).flow ↔ 0 < D.p (t x) (turn (t x) x) :=
    D.arrival_pos _ _
  have meet : Binary.Rule t load mark := by
    intro x i j hi hj ne ti tj pi pj
    have li : load (turn i x) = D.arrival i x := by unfold load; rw [ti,invol]
    have lj : load (turn j x) = D.arrival j x := by unfold load; rw [tj,invol]
    rw [li] at pi
    rw [lj] at pj
    rw [li,lj]
    exact C.meeting hi hj ne ((D.arrival_pos i _).mp pi) ((D.arrival_pos j _).mp pj)
      (load x) (best x)
  obtain ⟨x,hx⟩ := binary_meetings P load mark pos meet
  refine ⟨x,fun r => ?_⟩
  obtain ⟨a,A,card,mem⟩ := hx r
  exact ⟨a,A,card,fun y hy => ⟨(mem y hy).1,of_decide_eq_true (mem y hy).2⟩⟩

end Paper7.TreeGame
