import Paper7.MeetingPath
import Paper7.ScoreRouting

/-! # Paper 7, §§14.4–15.1. Positive flow and bounded scores -/

noncomputable section
open Function Set Classical MeasureTheory Filter Topology Paper7.Layer Paper7.Threshold Paper7.Barrier
namespace Paper7.TreeGame.Meetings
variable {n : ℕ} [NeZero n] {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {p : EdgeField n} {g t : X n → Palette n} {d : X n → ℕ}
  (M : Meetings μ p g t) (R : Propagation p g t d)

def amount (k : ℕ) (x : Ω) := p (t (M.vertex k x)) (M.vertex (k+1) x)

include R in
theorem measurable_amount (k : ℕ) : Measurable (M.amount k) := by
  have mt : Measurable t := measurable_to_countable' R.borel
  have h : Measurable (fun u : Palette n × X n => p u.1 u.2) :=
    measurable_from_prod_countable_right R.flow
  exact h.comp ((mt.comp (M.borel k)).prodMk (M.borel (k+1)))

include R in
theorem selected_good (k : ℕ) (x : Ω) :
    GoodEdge p g (t (M.vertex k x)) (M.vertex (k+1) x) := by
  rw [← M.step]
  exact (R.next _ (M.ready k x)).1

include R in
theorem persist (k : ℕ) (x : Ω) (h : 0 < M.amount k x) : 0 < M.amount (k+1) x := by
  unfold amount
  rw [← M.step (k+1)]
  apply (R.next _ (M.ready (k+1) x)).2
  refine ⟨_,?_,h⟩
  rw [← M.step,← linked]
  exact R.outgoing _

include R in
theorem descent (k : ℕ) (x : Ω) (h : ¬ 0 < M.amount k x) :
    d (M.vertex (k+1) x) < d (M.vertex k x) := by
  have hg := ((M.selected_good R k x).resolve_left h).2
  rw [← M.step,invol _ _] at hg
  have out := R.outgoing (M.vertex k x)
  rw [← hg] at out
  have lt := R.decrease _ out
  rwa [hg,M.step] at lt

variable [IsProbabilityMeasure μ]
include R in
theorem failure_limit :
    Tendsto (fun k => μ {x | ¬ 0 < M.amount k x}) atTop (𝓝 0) := by
  have f := Scores.zero_flow_limit (μ := μ) (fun k x => (M.amount k x).toNat)
    (fun k x => d (M.vertex k x))
  have pos (v : ℤ) : 0 < v.toNat ↔ 0 < v := by omega
  simp only [Int.toNat_eq_zero,pos] at f
  simp only [not_lt]
  exact f (fun k => measurableSet_le (M.measurable_amount R k) measurable_const)
    (M.persist R) (fun k x h => M.descent R k x (not_lt.mpr h))

include R in
theorem positive_limit :
    Tendsto (fun k => μ {x | 0 < M.amount k x}) atTop (𝓝 1) := by
  let E := fun k => {x | 0 < M.amount k x}
  have mon : Monotone E := monotone_nat_of_le_succ fun k x hx => M.persist R k x hx
  have all : ⋃ k, E k = univ := by
    apply eq_univ_of_forall
    intro x
    by_contra e
    have h (k) := M.descent R k x (fun u => e (mem_iUnion.mpr ⟨k,u⟩))
    have bound (k : ℕ) : d (M.vertex k x) + k ≤ d (M.vertex 0 x) := by
      induction k with
      | zero => simp
      | succ k ih => have := h k; omega
    have := bound (d (M.vertex 0 x)+1)
    omega
  have lim := tendsto_measure_iUnion_atTop (μ := μ) mon
  rw [all,measure_univ] at lim
  exact lim

end Paper7.TreeGame.Meetings
