import Mathlib.MeasureTheory.Integral.IntegrableOn
import Paper7.BarrierSection

/-!
# Paper 7 §§12.2–12.5. Reduction to the rooted interior law

The input is a stationary law of completed
interiors with a specified exterior strategy on each reserved edge.
BandSample constructs this law. No coverage or distance estimate is imposed.
-/

noncomputable section

open Paper7.Barrier Paper7.Threshold Paper2.EdgeGame Set Function Classical
open Paper7.Arrays.Example (Γ)
open MeasureTheory

namespace Paper7.TreeGame

variable {n : ℕ} [NeZero n]

/-- A sample consists of a rooted interior with every side game completed.
The newest bit comes first in word. Internal moves include stationary ones
for absent colors, which carry zero flow. The map parent is the fixed
rule for reading the preceding type. -/
structure Samples (n : ℕ) [NeZero n] (τ : Palette n → Second ℕ) (parent : X n → X n)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) where
  pt : Ω → X n
  measurable : Measurable pt
  word : Ω → List Bool
  move : Palette n → Ω → Ω
  stationary : ∀ c, MeasurePreserving (move c) μ μ
  internal : Ω → Palette n → Prop
  mb : ∀ c, MeasurableSet {x | internal x c}
  reverse : ∀ x c, internal x c → internal (move c x) c
  projects : ∀ x c, internal x c → pt (move c x) = turn c (pt x)
  fixed : ∀ x c, ¬internal x c → move c x = x
  through : ∀ x c, 0 < heightLabel (word x) → internal x c
  lipschitz : ∀ x c, heightLabel (word x) ≤ heightLabel (word (move c x)) + 1
  child : Ω → Bool → Palette n
  enabled : ∀ x b, internal x (child x b)
  append : ∀ x b, word (move (child x b) x) = b :: word x
  previous : ∀ x, word x ≠ [] → ∃ c, word (move c x) = (word x).tail ∧
    pt (move c x) = parent (pt x)
  reserve : ∀ x, heightLabel (word x) = 0 → ∃ c, ¬internal x c
  port : ∀ x c, ¬internal x c → c ∈ (star (pt x)).out ∧
    ∃ a, head c a (againstFirst (τ c) a) = turn c (pt x)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {τ : Palette n → Second ℕ} {parent : X n → X n}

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

namespace Samples

variable (S : Samples n τ parent Ω μ) (p : EdgeField n)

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

theorem outlet {d : X n → ℕ} {K : ℕ}
    (gate : ∀ i a, Goal (score p) (nearDist d) true i K (a,againstFirst (τ i) a))
    (x : Ω) (i : Palette n) (he : ¬ S.internal x i) :
    0 ≤ S.cost p i x ∧ (S.cost p i x = 0 → d (turn i (S.pt x)) ≤ K) := by
  obtain ⟨h,a,ha⟩ := S.port x i he
  have hn : i ∉ (star (S.pt x)).inc := fun e => (star _).unique e h
  have e := gate i a
  simp only [Goal,inward,score,nearDist,ite_true,ha] at e
  simp only [cost,ite_eq_right he,term,Star.activeSet,ite_eq_left (Finset.mem_union_right _ h),
    show (star (S.pt x)).role i = false from decide_eq_false hn,value,Bool.false_eq_true,
    ite_false,neg_nonneg,neg_eq_zero,Int.cast_nonpos,Int.cast_eq_zero]
  omega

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

/-- From exterior strategies to the rooted cancellation and its geometric consequences. -/
theorem build_with_children {d : X n → ℕ} {K : ℕ}
    (gate : ∀ i a, Goal (score p) (nearDist d) true i K (a,againstFirst (τ i) a))
    (nonneg : ∀ x, 0 ≤ div p x) (covers : ∀ x, div p x = 0 → 0 < d x)
    (hi : ∀ i, Integrable (S.flow p i) μ) :
    ∃ (L : InteriorLaw (Palette n) μ) (T : Interior L turn d K), T.Reads parent ∧
      ∀ x b, T.child x b = S.child x b ∧ T.pt x = S.pt x := by
  let L : InteriorLaw (Palette n) μ := {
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
      · exact (S.outlet p gate x i h).1
    balance := S.balance p }
  let T : Interior L turn d K := {
    pt := S.pt
    word := S.word
    child := S.child
    append := S.append
    projects := fun x b => S.projects _ _ (S.enabled x b)
    parent := fun x hx => by obtain ⟨i,h,_⟩ := S.previous x hx; exact ⟨i,h⟩
    covered := fun x hx => covers (S.pt x) (Int.cast_eq_zero.mp hx)
    closed := fun x i h => ⟨i,S.projects x i (S.through x i h),S.lipschitz x i⟩
    reserved := fun x h hz => by
      obtain ⟨i,he⟩ := S.reserve x h
      exact ⟨i,(S.outlet p gate x i he).2 (hz i)⟩ }
  exact ⟨L,T,S.previous,fun _ _ => ⟨rfl,rfl⟩⟩

theorem build {d : X n → ℕ} {K : ℕ}
    (gate : ∀ i a, Goal (score p) (nearDist d) true i K (a,againstFirst (τ i) a))
    (nonneg : ∀ x, 0 ≤ div p x) (covers : ∀ x, div p x = 0 → 0 < d x)
    (hi : ∀ i, Integrable (S.flow p i) μ) :
    ∃ (L : InteriorLaw (Palette n) μ) (T : Interior L turn d K), T.Reads parent := by
  obtain ⟨L,T,h,_⟩ := S.build_with_children p gate nonneg covers hi
  exact ⟨L,T,h⟩

end Samples
end Paper7.TreeGame
