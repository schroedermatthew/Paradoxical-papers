import Paper7.ScoreProcess

/-!
# Paper 7, §15.4. Radius three with at least three inputs

This section uses the five-grade table, distinct from the four scores in §15.5.
The local rule records the traversal counts *after* the exchanges. No bound on
the number of traversals per arrow is needed.
-/

namespace Paper7.Scores

def Load.grade (a : Load) : ℕ :=
  if 0 < a.last then 5 else if 2 ≤ a.middle then 4 else
  if 0 < a.middle then (if 2 ≤ a.flow then 3 else 2) else
  if 0 < a.flow then 1 else 0

theorem grade_one_iff (a : Load) : 1 ≤ a.grade ↔ 0 < a.flow := by
  unfold Load.grade Load.flow
  split_ifs <;> omega

theorem grade_five_iff (a : Load) : 5 ≤ a.grade ↔ 0 < a.last := by
  unfold Load.grade
  split_ifs <;> omega

variable {n : ℕ}

def positives (b : Fin (n+1) → Load) :=
  Finset.univ.filter fun i => 0 < (b i).flow

/-- At a vertex with positive inputs, count all n+1 output slots.
A nonpositive output has zero forward load in this table. The slots
and returns inequalities apply only when no positive output has a last step. -/
structure Routing (a : Fin n → Load) (b : Fin (n+1) → Load) (z : Fin (n+1)) : Prop where
  ends : ∑ i, (a i).last ≤ 1
  first : ∀ i, (b i).first ≤ 1
  best : ∀ i, (b i).grade ≤ (b z).grade
  flow : ∑ i, (a i).flow ≤ ∑ i, (b i).flow
  slots : (∀ i, (b i).last = 0) →
    (positives b).card + ∑ i, (a i).middle ≤ n+1
  returns : (∀ i, (b i).last = 0) →
    ∑ i, (a i).flow ≤ (∑ i, (a i).last) + ∑ i, (b i).middle

/-- Pointwise lower bound summed over the inputs. -/
private theorem in_lower {j : ℕ} {f : Fin n → ℕ} (h : ∀ i, j ≤ f i) :
    n * j ≤ ∑ i, f i := by
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i))

/-- A cap on flows of positive outputs bounds their sum. -/
theorem out_upper {j : ℕ} {b : Fin (n+1) → Load} (h : ∀ i, (b i).flow ≤ j) :
    ∑ i, (b i).flow ≤ (positives b).card * j := by
  calc
    _ = ∑ i ∈ positives b, (b i).flow := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      exact fun i hi hi' => Nat.eq_zero_of_not_pos (fun hp =>
        hi' (Finset.mem_filter.mpr ⟨hi, hp⟩))
    _ ≤ ∑ _i ∈ positives b, j := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by simp

theorem Routing.promote {a : Fin n → Load} {b : Fin (n+1) → Load} {z : Fin (n+1)}
    (h : Routing a b z) (hn : 3 ≤ n) {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 4)
    (ha : ∀ i, j ≤ (a i).grade) : j+1 ≤ (b z).grade := by
  by_contra! bad
  have hb (i) : (b i).grade ≤ j := by have := h.best i; omega
  have hz (i) : (b i).last = 0 := by
    have := hb i
    have := grade_five_iff (b i)
    omega
  have h₁ : n * 1 ≤ ∑ i, (a i).flow := in_lower (fun i =>
    (grade_one_iff _).mp (hj.trans (ha i)))
  have hf := h.flow
  have he := h.ends
  have hs := h.slots hz
  have hq : 0 < (positives b).card := by
    obtain ⟨i, hi, hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show (∑ i, (b i).flow) ≠ 0 by omega)
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, Nat.pos_of_ne_zero hi'⟩⟩
  by_cases h1 : j = 1
  · have hm (i) : (b i).middle = 0 := by
      have hbi := hb i
      unfold Load.grade at hbi
      split_ifs at hbi <;> omega
    have bound := h.returns hz
    simp only [hm, Finset.sum_const_zero] at bound
    omega
  have h₂ : n * 1 ≤ ∑ i, ((a i).last + (a i).middle) := by
    apply in_lower
    intro i
    have hai := ha i
    unfold Load.grade at hai
    split_ifs at hai <;> omega
  rw [Finset.sum_add_distrib] at h₂
  by_cases h2 : j = 2
  · have cap : ∀ i, (b i).flow ≤ 1 := by
      intro i
      have hbi := hb i
      have hfirst := h.first i
      unfold Load.grade Load.flow at hbi
      unfold Load.flow
      split_ifs at hbi <;> omega
    have := out_upper cap
    omega
  have h₃ : n * 2 ≤ ∑ i, ((a i).last + (a i).flow) := by
    apply in_lower
    intro i
    have hai := ha i
    unfold Load.grade Load.flow at hai
    unfold Load.flow
    split_ifs at hai <;> omega
  rw [Finset.sum_add_distrib] at h₃
  by_cases h3 : j = 3
  · have cap : ∀ i, (b i).flow ≤ 2 := by
      intro i
      have hbi := hb i
      have hfirst := h.first i
      unfold Load.grade Load.flow at hbi
      unfold Load.flow
      split_ifs at hbi <;> omega
    have := out_upper cap
    omega
  have h₄ : n * 2 ≤ ∑ i, (2 * (a i).last + (a i).middle) := by
    apply in_lower
    intro i
    have hai := ha i
    unfold Load.grade at hai
    split_ifs at hai <;> omega
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h₄
  omega

/-- The next meeting after grade five contradicts endpoint uniqueness. -/
theorem no_all_last {a : Fin n → Load} (hn : 2 ≤ n)
    (he : ∑ i, (a i).last ≤ 1) (ha : ∀ i, 5 ≤ (a i).grade) : False := by
  have h : n * 1 ≤ ∑ i, (a i).last := in_lower (fun i => (grade_five_iff _).mp (ha i))
  omega

open MeasureTheory Filter Set Topology
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- §§14.4 and 15.1. Any bounded positive score that increases at each full
meeting is impossible. Equal marginal laws suffice, even for dependent inputs. -/
theorem escalation_impossible (R : ℕ) (output : ℕ → Ω → ℕ) (input : ℕ → Ω → Fin n → ℕ)
    (same : ∀ k i j, μ {ω | input k ω i ≤ j} = μ {ω | output k ω ≤ j})
    (start : Tendsto (fun k => μ {ω | output k ω = 0}) atTop (𝓝 0))
    (cap : ∀ k ω, output k ω ≤ R)
    (step : ∀ k ω j, 1 ≤ j → j ≤ R → (∀ i, j ≤ input k ω i) → j+1 ≤ output (k+1) ω) :
    False := by
  have boot (j : ℕ) (hj : j ≤ R) :
      Tendsto (fun k => μ {ω | output (k+j) ω ≤ j}) atTop (𝓝 0) := by
    induction j with
    | zero => simpa using start
    | succ j ih =>
      have hlim := ENNReal.Tendsto.const_mul (a := ↑n) (ih (by omega))
        (Or.inr (ENNReal.natCast_ne_top _))
      rw [mul_zero] at hlim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ => bot_le) ?_
      intro k
      let E := fun i => {ω | input (k+j) ω i ≤ j}
      calc
        _ ≤ μ (⋃ i, E i) := by
          refine measure_mono fun ω hω => ?_
          change output (k+j+1) ω ≤ j+1 at hω
          by_contra hnone
          have hu := step (k+j) ω (j+1) (by omega) hj (fun i =>
            Nat.lt_of_not_ge (fun hi => hnone (mem_iUnion.mpr ⟨i, hi⟩)))
          omega
        _ ≤ ∑ i, μ (E i) := measure_iUnion_fintype_le μ E
        _ = ∑ _i : Fin n, μ {ω | output (k+j) ω ≤ j} :=
          Finset.sum_congr rfl fun i _ => same _ _ _
        _ = _ := by simp
  have impossible : (1 : ℝ≥0∞) ≤ 0 := by
    refine ge_of_tendsto (boot R le_rfl) (Eventually.of_forall fun k => ?_)
    simp [cap]
  exact one_pos.not_ge impossible

/-- §15.1. The input witnessing paths cannot all end here. Without opposition
a continuation witnesses a strictly greater position score on an output. -/
theorem no_unopposed_process (hn : 2 ≤ n) (R : ℕ)
    (output : ℕ → Ω → ℕ) (input : ℕ → Ω → Fin n → ℕ)
    (same : ∀ k i j, μ {ω | input k ω i ≤ j} = μ {ω | output k ω ≤ j})
    (start : Tendsto (fun k => μ {ω | output k ω = 0}) atTop (𝓝 0))
    (cap : ∀ k ω, output k ω ≤ R)
    (witnesses : ∀ k ω, (∀ i, 0 < input k ω i) →
      ∃ ends : Fin n → Prop, (∀ i i', ends i → ends i' → i = i') ∧
        (∀ i, ¬ ends i → input k ω i < output (k+1) ω)) : False := by
  apply escalation_impossible R output input same start cap
  intro k ω j hj _ hi
  obtain ⟨ends, unique, next⟩ := witnesses k ω (fun i => hj.trans (hi i))
  have hex : ∃ i, ¬ ends i := by
    by_contra! h
    have eq := unique ⟨0, by omega⟩ ⟨1, by omega⟩ (h _) (h _)
    exact absurd (congrArg Fin.val eq) (by simp)
  obtain ⟨i, he⟩ := hex
  exact Nat.lt_of_le_of_lt (hi i) (next i he)

/-- §15.4. In the process of Lemma 5, the post-exchange routing constraints
for radius three cannot hold when n is at least three. -/
theorem no_radius_three_process (hn : 3 ≤ n)
    (output : ℕ → Ω → Load) (input : ℕ → Ω → Fin n → Load)
    (same : ∀ k i j, μ {ω | (input k ω i).grade ≤ j} = μ {ω | (output k ω).grade ≤ j})
    (distance : ℕ → Ω → ℕ)
    (meas : ∀ k, MeasurableSet {ω | (output k ω).flow = 0})
    (persist : ∀ k ω, 0 < (output k ω).flow → 0 < (output (k+1) ω).flow)
    (descend : ∀ k ω, (output k ω).flow = 0 → distance (k+1) ω < distance k ω)
    (routing : ∀ k ω, (∀ i, 0 < (input k ω i).flow) →
      ∃ b z, Routing (input k ω) b z ∧ output (k+1) ω = b z) : False := by
  apply escalation_impossible 5 (fun k ω => (output k ω).grade)
    (fun k ω i => (input k ω i).grade) same
  · have equiv (a : Load) : a.grade = 0 ↔ a.flow = 0 := by
      have := grade_one_iff a
      omega
    simp only [equiv]
    exact zero_flow_limit (fun k ω => (output k ω).flow) distance meas persist descend
  · intro k ω
    unfold Load.grade
    split_ifs <;> decide
  · intro k ω j hj hj' hi
    obtain ⟨b, z, hb, hout⟩ := routing k ω
      (fun i => (grade_one_iff _).mp (hj.trans (hi i)))
    rw [hout]
    by_cases h : j ≤ 4
    · exact hb.promote hn hj h hi
    exact (no_all_last (by omega) hb.ends (fun i => (show 5 ≤ j by omega).trans (hi i))).elim

end Paper7.Scores
