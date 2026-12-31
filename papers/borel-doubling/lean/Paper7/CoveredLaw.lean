import Paper7.CoveredWeights

/-! # Paper 7, §12.3. Flux cancellation with the new choice of internal slots

The balance and integrability arguments follow BarrierInterior. This time
there is no heightLabel-based reserve condition or Lipschitz assumption. -/

noncomputable section
open Paper7.Barrier Paper7.Threshold Paper2.EdgeGame Set Function Classical MeasureTheory
namespace Paper7.TreeGame.Covered
variable {n : ℕ} [NeZero n]

/-- Stationary completed interiors without a prescribed distance profile. -/
structure Scene (n : ℕ) [NeZero n] (τ : Palette n → Second ℕ)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) where
  pt : Ω → X n
  measurable : Measurable pt
  move : Palette n → Ω → Ω
  stationary : ∀ c, MeasurePreserving (move c) μ μ
  internal : Ω → Palette n → Prop
  mb : ∀ c, MeasurableSet {x | internal x c}
  reverse : ∀ x c, internal x c → internal (move c x) c
  projects : ∀ x c, internal x c → pt (move c x) = turn c (pt x)
  fixed : ∀ x c, ¬internal x c → move c x = x
  port : ∀ x c, ¬internal x c → c ∈ (star (pt x)).out ∧
    ∃ a, head c a (againstFirst (τ c) a) = turn c (pt x)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {τ : Palette n → Second ℕ}

private def term (p : EdgeField n) (i : Palette n) (x : X n) : ℤ :=
  if i ∈ (star x).activeSet then value p i ((star x).role i) x else 0

omit [NeZero n] in
private theorem terms (p : EdgeField n) (x : X n) : ∑ i, term p i x = div p x := by
  unfold term
  rw [← Finset.sum_filter]
  simp [sum_value]

omit [NeZero n] in
private theorem opposite (p : EdgeField n) (i : Palette n) (x : X n) :
    term p i (turn i x) = -term p i x := by
  by_cases ha : (star x).has i
  · obtain ⟨hb,he⟩ := role_other ha
    unfold term Star.activeSet
    rw [ite_eq_left (Finset.mem_union.mpr hb),ite_eq_left (Finset.mem_union.mpr ha),he,value_flip]
  · rw [absent ha]
    have hn : i ∉ (star x).activeSet := fun h => ha (Finset.mem_union.mp h)
    simp [term,hn]

namespace Scene

variable (S : Scene n τ Ω μ) (p : EdgeField n)

def flow (i : Palette n) (x : Ω) : ℝ :=
  if S.internal x i then term p i (S.pt x) else 0

def cost (i : Palette n) (x : Ω) : ℝ :=
  if S.internal x i then 0 else -(term p i (S.pt x) : ℝ)

theorem rev (i : Palette n) (x : Ω) :
    S.flow p i (S.move i x) = -S.flow p i x := by
  by_cases h : S.internal x i
  · simp only [flow,ite_eq_left h,ite_eq_left (S.reverse _ _ h),S.projects _ _ h,
      opposite,Int.cast_neg]
  · simp [flow,S.fixed _ _ h,h]

theorem balance (x) :
    ∑ i, S.flow p i x = (div p (S.pt x) : ℝ) + ∑ i, S.cost p i x := by
  rw [← sub_eq_iff_eq_add,← Finset.sum_sub_distrib,← terms,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold flow cost
  split <;> simp

theorem outlet
    (gate : ∀ i a, p i (head i a (againstFirst (τ i) a)) ≤ 0)
    (x : Ω) (i : Palette n) (he : ¬ S.internal x i) :
    0 ≤ S.cost p i x := by
  obtain ⟨h,a,ha⟩ := S.port x i he
  have hn : i ∉ (star (S.pt x)).inc := fun e => (star _).unique e h
  have e := gate i a
  rw [ha] at e
  simp only [cost,ite_eq_right he,term,Star.activeSet,ite_eq_left (Finset.mem_union_right _ h),
    show (star (S.pt x)).role i = false from decide_eq_false hn,value,Bool.false_eq_true,
    ite_false,neg_nonneg,Int.cast_nonpos]
  exact e

/-- Bounded measurable game scores give integrable internal flows. -/
theorem integrable [IsProbabilityMeasure μ] (hp : ∀ i, Measurable (p i))
    (hb : ∃ B : ℤ, 0 ≤ B ∧ ∀ i x, -B ≤ p i x ∧ p i x ≤ B)
    (i : Palette n) : Integrable (S.flow p i) μ := by
  obtain ⟨B,h₀,hb⟩ := hb
  have hs : Measurable (star (n := n)) :=
    ((IsLocallyConstant.iff_continuous _).mp local_star).measurable
  have hv : Measurable (term p i) := by
    unfold term value
    have ha : MeasurableSet {x : X n | i ∈ (star x).activeSet} :=
      (Set.to_countable {s : Star n | i ∈ s.activeSet}).measurableSet.preimage hs
    have hr : MeasurableSet {x : X n | (star x).role i = true} :=
      (Set.to_countable {s : Star n | s.role i = true}).measurableSet.preimage hs
    exact Measurable.ite ha (Measurable.ite hr (hp i).neg
      ((hp i).comp (continuous_turn i).measurable)) measurable_const
  have hm : Measurable (S.flow p i) :=
    Measurable.ite (S.mb i) ((measurable_of_countable (fun z : ℤ => (z:ℝ))).comp (hv.comp S.measurable)) measurable_const
  apply Integrable.of_bound hm.aestronglyMeasurable (B:ℝ)
  apply Filter.Eventually.of_forall
  intro x
  have hh := hb i (S.pt x)
  have ht := hb i (turn i (S.pt x))
  unfold flow term value
  rw [Real.norm_eq_abs,abs_le]
  split_ifs <;> constructor <;> norm_cast <;> omega

def law
    (gate : ∀ i a, p i (head i a (againstFirst (τ i) a)) ≤ 0)
    (nonneg : ∀ x, 0 ≤ div p x)
    (hi : ∀ i, Integrable (S.flow p i) μ) :
    InteriorLaw (Palette n) μ := {
    turn := S.move
    stationary := S.stationary
    flow := S.flow p
    integrable := hi
    reverse := S.rev p
    hole := fun x => div p (S.pt x)
    cost := S.cost p
    hole_nonneg := fun x => by exact_mod_cast nonneg (S.pt x)
    cost_nonneg := fun i x => by
      by_cases h : S.internal x i
      · simp [cost,h]
      · exact S.outlet p gate x i h
    balance := S.balance p }

end Scene
end Paper7.TreeGame.Covered
