import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Paper7.ScoreTree

/-!
# Paper 7, §§14.4 and 15.5. Finding all heights in one tree

The probabilistic input is given by a path and the measure-preserving label
translations of §14.4. In particular, joint independence is never required.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Paper7.Scores

variable {Ω V τ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

namespace Tree

variable (T : Tree V τ)

/-- Selection alone, without imposing positive flow at the bottom. -/
def Selected : ℕ → V → Prop
  | 0, _ => True
  | h+1, x => T.select (T.L x) = x ∧ T.select (T.R x) = x ∧
      Selected h (T.L x) ∧ Selected h (T.R x)

theorem full_of_selected {h : ℕ} {x : V} (hs : T.Selected h x)
    (hb : ∀ y, T.Below h x y → 0 < (T.load y).flow) : T.Full h x := by
  induction h generalizing x with
  | zero => exact hb x rfl
  | succ h ih =>
    obtain ⟨hl, hr, ha, hc⟩ := hs
    exact ⟨hl, hr, ih ha fun y hy => hb y (Or.inl hy),
      ih hc fun y hy => hb y (Or.inr hy)⟩

end Tree

/-- Lemma 5, final step. The failure events of a path that descends in
distance until reaching positive flow shrink to a null event. -/
theorem zero_flow_limit [IsFiniteMeasure μ] (flow dist : ℕ → Ω → ℕ)
    (meas : ∀ k, MeasurableSet {ω | flow k ω = 0})
    (persist : ∀ k ω, 0 < flow k ω → 0 < flow (k+1) ω)
    (descend : ∀ k ω, flow k ω = 0 → dist (k+1) ω < dist k ω) :
    Tendsto (fun k => μ {ω | flow k ω = 0}) atTop (𝓝 0) := by
  let E : ℕ → Set Ω := fun k => {ω | flow k ω = 0}
  have decreasing : Antitone E := by
    refine antitone_nat_of_succ_le fun k ω hk => ?_
    change flow (k+1) ω = 0 at hk
    change flow k ω = 0
    exact Nat.eq_zero_of_not_pos (fun h => (persist k ω h).ne' hk)
  have empty : (⋂ k, E k) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun ω hω => ?_
    have allzero : ∀ k, flow k ω = 0 := mem_iInter.mp hω
    have bound (k : ℕ) : dist k ω + k ≤ dist 0 ω := by
      induction k with
      | zero => simp
      | succ k ih =>
        have := descend k ω (allzero k)
        omega
    have := bound (dist 0 ω + 1)
    omega
  have limit := tendsto_measure_iInter_atTop (μ := μ)
    (fun k => (meas k).nullMeasurableSet) decreasing ⟨0, measure_ne_top μ _⟩
  rw [empty, measure_empty] at limit
  exact limit

/-- Path, label translations, and local post-exchange data. At each height
the translations enumerate the bottom outputs by reading the earlier level
in the translated realization. Positivity at the bottom is not assumed. -/
structure Process (Ω V τ : Type*) [MeasurableSpace Ω] (μ : Measure Ω) where
  tree : Ω → Tree V τ
  vertex : ℕ → Ω → V
  chain : ∀ k ω, (tree ω).select (vertex k ω) = vertex (k+1) ω
  distance : Ω → V → ℕ
  descend : ∀ k ω, ((tree ω).load (vertex k ω)).flow = 0 →
    distance ω (vertex (k+1) ω) < distance ω (vertex k ω)
  persist : ∀ k ω, 0 < ((tree ω).load (vertex k ω)).flow →
    0 < ((tree ω).load (vertex (k+1) ω)).flow
  meas : ∀ k, MeasurableSet {ω | ((tree ω).load (vertex k ω)).flow = 0}
  selected : ∀ k h ω, (tree ω).Selected h (vertex (k+h) ω)
  translate : (k h : ℕ) → Fin (2^h) → Ω → Ω
  preserves : ∀ k h i, MeasurePreserving (translate k h i) μ μ
  cover : ∀ k h ω y, (tree ω).Below h (vertex (k+h) ω) y →
    ∃ i, ((tree ω).load y).flow =
      ((tree (translate k h i ω)).load (vertex k (translate k h i ω))).flow

namespace Process
variable (P : Process Ω V τ μ)

def failure (k : ℕ) : Set Ω := {ω | ((P.tree ω).load (P.vertex k ω)).flow = 0}

theorem failure_limit [IsFiniteMeasure μ] :
    Tendsto (fun k => μ (P.failure k)) atTop (𝓝 0) :=
  zero_flow_limit (fun k ω => ((P.tree ω).load (P.vertex k ω)).flow)
    (fun k ω => P.distance ω (P.vertex k ω)) P.meas P.persist P.descend

/-- A union bound over the 2^h translates, with the same law for each. -/
theorem failure_bound (k h : ℕ) :
    μ {ω | ¬ (P.tree ω).Full h (P.vertex (k+h) ω)} ≤
      (↑(2^h : ℕ) : ℝ≥0∞) * μ (P.failure k) := by
  let E := fun i => P.translate k h i ⁻¹' P.failure k
  calc
    _ ≤ μ (⋃ i, E i) := by
      refine measure_mono fun ω hω => ?_
      by_contra hnone
      refine hω ((P.tree ω).full_of_selected (P.selected k h ω) ?_)
      intro y hy
      obtain ⟨i, hi⟩ := P.cover k h ω y hy
      rw [hi]
      exact Nat.pos_of_ne_zero (fun hz => hnone (mem_iUnion.mpr ⟨i, hz⟩))
    _ ≤ ∑ i, μ (E i) := measure_iUnion_fintype_le μ E
    _ = ∑ _i : Fin (2^h), μ (P.failure k) := by
      exact Finset.sum_congr rfl fun i _ =>
        (P.preserves k h i).measure_preimage (P.meas k).nullMeasurableSet
    _ = _ := by simp

/-- Countable intersection over heights, retaining one realization. -/
theorem all_heights [IsFiniteMeasure μ] :
    ∀ᵐ ω ∂μ, ∀ h, ∃ k, (P.tree ω).Full h (P.vertex (k+h) ω) := by
  rw [ae_all_iff]
  intro h
  rw [ae_iff]
  let a : ℝ≥0∞ := ↑(2^h : ℕ)
  have lim := ENNReal.Tendsto.const_mul (a := a) P.failure_limit
    (Or.inr (ENNReal.natCast_ne_top _))
  rw [mul_zero] at lim
  apply le_antisymm _ bot_le
  apply ge_of_tendsto lim
  refine Eventually.of_forall fun k => le_trans (measure_mono ?_) (P.failure_bound k h)
  exact fun ω hω hk => hω ⟨k, hk⟩

end Process

/-- Proposition 6 from the selected process and local traversal constraints.
The same realization witnesses every depth, including zero. -/
theorem proposition6_of_process [IsProbabilityMeasure μ] (P : Process Ω V τ μ) :
    ∃ ω, ∀ r : ℕ, ∃ y, (2 * 2^r + 4) / 5 ≤ ((P.tree ω).markedKinds r y).card := by
  obtain ⟨ω, hω⟩ := P.all_heights.exists
  refine ⟨ω, (P.tree ω).two_fifths ?_⟩
  intro h
  obtain ⟨k, hk⟩ := hω h
  exact ⟨_, hk⟩

/-! ## A consistency check on the hypotheses of Proposition 6

A dyadic tree with a distinguished infinite path has alternating pairs of
last and middle arrivals. At even vertices the local data reproduce Figure 7.
At odd vertices the selector takes a last step. This is an example of the
abstract process of counts. It asserts neither a Borel compression nor a
realization of the counts by paths in the original space.
-/

namespace Dyadic

abbrev Node := ℕ × ℤ

def parent (x : Node) : Node := (x.1 / 2, x.2 - 1)
def left (x : Node) : Node := (2*x.1 + 1, x.2 + 1)
def right (x : Node) : Node := (2*x.1, x.2 + 1)
def loads (x : Node) : Load := if x.1 % 2 = 0 then ⟨0, 1, 0⟩ else ⟨1, 0, 0⟩

theorem flow_one (x : Node) : (loads x).flow = 1 := by
  unfold loads
  split <;> rfl

def tree : Tree Node Node where
  L := left
  R := right
  distinct x := by simp [left, right]
  select := parent
  kind := id
  step := parent
  follows _ := rfl
  recover h _ := h
  load := loads
  mark x := decide (x.1 % 2 = 0)
  meeting x _ _ _ _ := by
    have hl : loads (left x) = ⟨1, 0, 0⟩ := by simp [loads, left]
    have hr : loads (right x) = ⟨0, 1, 0⟩ := by simp [loads, right]
    rw [hl, hr]
    by_cases he : x.1 % 2 = 0
    · simpa [loads, he] using figure7.1
    · simp [loads, he]
      exact ⟨by decide, fun h => (by contradiction)⟩

theorem selected (h : ℕ) (x : Node) : tree.Selected h x := by
  induction h generalizing x with
  | zero => trivial
  | succ h ih =>
    refine ⟨?_, ?_, ih _, ih _⟩
    · change parent (left x) = x
      simp [parent, left]
      exact Prod.ext (show (2*x.1+1)/2 = x.1 by omega) rfl
    · change parent (right x) = x
      simp [parent, right]

/-- All translated observations in this process have flow one. -/
noncomputable def process : Process Unit Node Node (Measure.dirac ()) where
  tree _ := tree
  vertex k _ := (0, -(k : ℤ))
  chain k _ := by
    change parent (0, -(k : ℤ)) = _
    simp [parent, sub_eq_add_neg, add_comm]
  distance _ _ := 0
  descend k _ := by simp [tree, flow_one]
  persist k _ := by simp [tree, flow_one]
  meas k := by simp [tree, flow_one]
  selected _ h _ := selected h _
  translate _ _ _ := id
  preserves _ _ _ := MeasurePreserving.id _
  cover _ h _ _ _ := ⟨⟨0, by positivity⟩, by simp [tree, flow_one]⟩

theorem process_nonempty : Nonempty (Process Unit Node Node (Measure.dirac ())) :=
  ⟨process⟩

/-- Every positive depth has exactly half its rooted types marked. -/
theorem marked_half (r : ℕ) (x : Node) : (tree.markedKinds (r+1) x).card = 2^r := by
  have full (z : Node) (k : ℕ) : tree.Full k z :=
    tree.full_of_selected (selected k z) fun y _ => by simp [tree, flow_one]
  rw [tree.markedKinds_card (full _ _)]
  induction r generalizing x with
  | zero => simp [Tree.total, Tree.M, tree, left, right]
  | succ r ih =>
    rw [Tree.total, ih, ih, pow_succ]
    omega

end Dyadic

end Paper7.Scores
