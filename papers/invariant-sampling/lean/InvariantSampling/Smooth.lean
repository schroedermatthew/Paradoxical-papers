import InvariantSampling.Rows
import InvariantSampling.MenusBasic

/-! Section 4. An increasing deterministic sequence works on smooth classes.
At step k we test the loss itself against the geometric budget on all
pairs among the first k+1 points seen from the representative. -/

open Filter MeasureTheory Set Topology
open scoped ENNReal
noncomputable section
namespace InvariantSampling

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω] {E : Setoid X}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

def deterministic (μ : Measure Ω) [IsProbabilityMeasure μ] (b : ℕ → X → ℕ)
    (mb : ∀ k, Measurable (b k)) (ib : ∀ k x y, E.r x y → b k x = b k y) :
    Scheme E μ where
  w k j _ x := if j = b k x then 1 else 0
  measurable k j := Measurable.ite (measurableSet_eq_fun measurable_const
    ((mb k).comp measurable_snd)) measurable_const measurable_const
  nonneg k j ω x := by split <;> norm_num
  total k ω x := hasSum_ite_eq _ _
  tight k x ε h := by
    refine ⟨b k x + 1, fun z hz => ?_⟩
    rw [ib k x z hz]
    simp [integral_const, probReal_univ, h]

lemma deterministic_average (r : Rows E) (b : ℕ → X → ℕ)
    (mb : ∀ k, Measurable (b k)) (ib : ∀ k x y, E.r x y → b k x = b k y)
    (k : ℕ) (ω : Ω) (x : X) :
    average r (deterministic μ b mb ib) k ω x = r.p (b k x) x := by
  ext U hU
  rw [average, Measure.sum_apply _ hU, tsum_eq_single (b k x)]
  · simp [deterministic]
  · intro j hj
    simp [deterministic, hj]

variable [StandardBorelSpace X] (a : Enumeration E) (r : Rows E) (L : Loss)

private def Good (k j : ℕ) (x : X) : Prop :=
  ∀ i l : Fin (k + 1),
    L.Φ (variation (r.p j (a.T i x)) (r.p j (a.T l x))) ≤ (1/2 : ℝ)^(k+1)

private lemma good_meas (k j : ℕ) : MeasurableSet {x | Good a r L k j x} := by
  unfold Good
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun l =>
    measurableSet_le (L.mono.measurable.comp
      (measurable_variation ((r.meas j).comp (a.meas i)) ((r.meas j).comp (a.meas l))))
      measurable_const

omit [StandardBorelSpace X] in
private lemma good_eventually (hr : Witness r) (k : ℕ) (x : X) :
    ∀ᶠ j in atTop, Good a r L k j x := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun l => ?_
  have hrel (i : ℕ) : E.r x (a.T i x) := (a.covers _ _).mpr ⟨i, rfl⟩
  have h := L.cont.tendsto.comp (hr _ _ (E.trans (E.symm (hrel i)) (hrel l)))
  rw [L.zero] at h
  exact h.eventually_le_const (by positivity)

private lemma clocks (hr : Witness r) : ∃ b : ℕ → X → ℕ,
    (∀ k, Measurable (b k)) ∧ (∀ x, StrictMono fun k => b k x) ∧
    ∀ k x, Good a r L k (b k x) x := by
  classical
  let F := {b : X → ℕ // Measurable b}
  have step (k : ℕ) (b : F) : ∃ c : F, ∀ x, b.val x < c.val x ∧ Good a r L k (c.val x) x := by
    let P (x : X) (j : ℕ) := b.val x < j ∧ Good a r L k j x
    have hp (x : X) : ∃ j, P x j :=
      ((eventually_gt_atTop (b.val x)).and (good_eventually a r L hr k x)).exists
    have hm (j : ℕ) : MeasurableSet {x | P x j} :=
      (measurableSet_lt b.property measurable_const).inter (good_meas a r L k j)
    exact ⟨⟨_, measurable_find hp hm⟩, fun x => Nat.find_spec (hp x)⟩
  choose advance hn using step
  let b : ℕ → F := Nat.rec ⟨fun _ => 0, measurable_const⟩ advance
  exact ⟨fun k => (b (k+1)).val, fun k => (b (k+1)).property,
    fun x => strictMono_nat_of_lt_succ fun k => (hn (k+1) (b (k+1)) x).1,
    fun k x => (hn k (b k) x).2⟩

include a

theorem smooth_indices (hr : Witness r) (hs : Menus.Smooth E) :
    ∃ b : ℕ → X → ℕ, (∀ k, Measurable (b k)) ∧ (∀ x, StrictMono fun k => b k x) ∧
    (∀ k x y, E.r x y → b k x = b k y) ∧
    ∀ x y, E.r x y → Summable fun k =>
      L.Φ (variation (r.p (b k x) x) (r.p (b k y) y)) := by
  obtain ⟨f, mf, hf, inv⟩ := hs
  obtain ⟨b, mb, hb, good⟩ := clocks a r L hr
  refine ⟨fun k x => b k (f x), fun k => (mb k).comp mf, fun x => hb (f x),
    fun k x y hxy => congrArg (b k) (inv x y hxy), fun x y hxy => ?_⟩
  obtain ⟨i, hi⟩ := (a.covers _ _).mp (E.symm (hf x))
  obtain ⟨l, hl⟩ := (a.covers _ _).mp (E.trans (E.symm (hf x)) hxy)
  have hg : Summable (fun k : ℕ => (1/2 : ℝ)^(k+1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  apply hg.of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop i, eventually_ge_atTop l] with k hki hkl
  have g := good k (f x) ⟨i, Nat.lt_succ_of_le hki⟩ ⟨l, Nat.lt_succ_of_le hkl⟩
  dsimp only at g
  rw [hi, hl] at g
  rw [← inv x y hxy, Real.norm_eq_abs, abs_of_nonneg]
  · exact g
  · exact L.zero.symm.le.trans (L.mono (variation_range _ _).1)

/-- In particular every probability space of outcomes supports the deterministic choice. -/
theorem smooth_success (μ : Measure Ω) [IsProbabilityMeasure μ] (hr : Witness r)
    (hs : Menus.Smooth E) : ∃ W : Scheme E μ, Succeeds r W L := by
  obtain ⟨b, mb, _, ib, hsumm⟩ := smooth_indices a r L hr hs
  refine ⟨deterministic μ b mb ib, fun x y hxy => ?_⟩
  have all (ω : Ω) : Summable (fun k => L.Φ (defect r (deterministic μ b mb ib) k ω x y)) := by
    simp only [defect, deterministic_average]
    exact hsumm x y hxy
  simp [all]

end InvariantSampling
