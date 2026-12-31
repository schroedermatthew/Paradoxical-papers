import Paper7.OrchardComplete

/-! # Paper 7 §13.2. Balance for a completed family of finite pieces

For every color we use the difference of its incoming scores at the two
endpoints. This also vanishes on absent colors. Retain this difference
on the interior and charge its negative at the reserved departures.
-/

noncomputable section
open Paper7.Threshold Paper7.Barrier Classical Function MeasureTheory

namespace Paper7.TreeGame.Orchard
open Port

variable {n : ℕ} (p : EdgeField n)

/-- The incoming contribution of one color, zero when absent or outgoing. -/
def incoming (i : Palette n) (x : X n) : ℤ :=
  if i ∈ (star x).inc then p i x else 0

def net (i : Palette n) (x : X n) := incoming p i (turn i x) - incoming p i x

theorem reverse (i : Palette n) (x : X n) :
    net p i (turn i x) = -net p i x := by
  simp [net,invol i x]

theorem net_out {i : Palette n} {x : X n} (ho : i ∈ (star x).out) :
    net p i x = p i (turn i x) := by
  have hi : i ∉ (star x).inc := fun h => (star x).unique h ho
  simp [net,incoming,hi,(linked _ _).mp ho]

theorem sum_net (x : X n) : (∑ i, net p i x) = div p x := by
  unfold net incoming
  simp only [← linked,Finset.sum_sub_distrib,← Finset.sum_filter,div]
  simp

theorem measurable_net (hp : ∀ i, Measurable (p i)) (i : Palette n) :
    Measurable (net p i) := by
  have m : MeasurableSet {x : X n | i ∈ (star x).inc} :=
    (Set.to_countable {s : Star n | i ∈ s.inc}).measurableSet.preimage
      local_star.continuous.measurable
  have hi : Measurable (incoming p i) := Measurable.ite m (hp i) measurable_const
  exact (hi.comp (continuous_turn i).measurable).sub hi

namespace Completion
variable {p : EdgeField n} {P : Templates n} {R : List Bool → Palette n → X n → Prop}
    (A : Completion P p R)

def flow (i : Palette n) (x : Ω n) : ℝ := if P.inner x i then net p i (A.z x) else 0

def cost (i : Palette n) (x : Ω n) : ℝ := if P.inner x i then 0 else -(net p i (A.z x) : ℝ)

theorem flip (i : Palette n) (x : Ω n) : A.flow i (P.go i x) = -A.flow i x := by
  by_cases h : P.inner x i
  · simp only [flow,ite_eq_left h,ite_eq_left (P.closed h),A.project _ _ h,reverse,Int.cast_neg]
  · simp [flow,P.stay h,h]

theorem balance (x : Ω n) :
    ∑ i, A.flow i x = (div p (A.z x) : ℝ) + ∑ i, A.cost i x := by
  rw [← sub_eq_iff_eq_add,← Finset.sum_sub_distrib,← sum_net,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold flow cost
  split <;> simp

theorem expense (hn : 2 ≤ n) (x : Ω n) (i : Palette n) (he : ¬P.inner x i) :
    0 ≤ A.cost i x ∧ (A.cost i x = 0 → R (Port.word x) i (turn i (A.z x))) := by
  have h : i ∈ (star (A.z x)).out := by rw [A.star_eq]; exact P.exterior hn he
  simp only [cost,ite_eq_right he,net_out p h,neg_nonneg,neg_eq_zero,Int.cast_nonpos,
    Int.cast_eq_zero]
  exact A.outlet x i he

theorem integrable {μ : Measure (Ω n)} [IsProbabilityMeasure μ]
    (hp : ∀ i, Measurable (p i))
    (hb : ∃ B : ℤ, 0 ≤ B ∧ ∀ i x, -B ≤ p i x ∧ p i x ≤ B)
    (i : Palette n) : Integrable (A.flow i) μ := by
  have hm : Measurable (A.flow i) :=
    Measurable.ite (P.inner_meas i)
      ((measurable_of_countable (fun z : ℤ => (z:ℝ))).comp
        ((measurable_net p hp i).comp A.measurable)) measurable_const
  obtain ⟨B,nb,bound⟩ := hb
  apply Integrable.of_bound hm.aestronglyMeasurable ((B+B:ℤ):ℝ)
  apply Filter.Eventually.of_forall
  intro x
  have h (z : X n) : -B ≤ incoming p i z ∧ incoming p i z ≤ B := by
    unfold incoming
    split
    · exact bound i z
    · omega
  have hh := h (A.z x)
  have ht := h (turn i (A.z x))
  rw [Real.norm_eq_abs,abs_le]
  unfold flow net
  split <;> constructor <;> norm_cast <;> omega

end Completion
end Paper7.TreeGame.Orchard
