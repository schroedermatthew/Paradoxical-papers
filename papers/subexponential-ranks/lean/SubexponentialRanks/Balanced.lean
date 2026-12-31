import SubexponentialRanks.Growth
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Prod

/-! # §6.1. A balanced level for two probability-preserving maps -/

open Set Filter Topology MeasureTheory
open scoped Classical symmDiff
noncomputable section
namespace SubexponentialRanks
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {u : X → ℤ}

def level (u : X → ℤ) (k : ℤ) := {x | k < u x}
def failure (T : X → X) (u : X → ℤ) := {x | u (T x) ≤ u x}
def delta (μ : Measure X) (T : Bool → X → X) (u : X → ℤ) :=
  max (μ.real (failure (T false) u)) (μ.real (failure (T true) u))

theorem measurable_level (m : Measurable u) (k : ℤ) : MeasurableSet (level u k) :=
  measurableSet_lt measurable_const m

theorem fade {A : ℕ → Set X} (m : ∀ i, MeasurableSet (A i))
    (d : Antitone A) (empty : ⋂ n, A n = ∅) :
    Tendsto (fun n => μ.real (A n)) atTop (𝓝 0) := by
  have e := tendsto_measure_iInter_atTop (μ := μ) (fun i => (m i).nullMeasurableSet)
    d ⟨0,measure_ne_top _ _⟩
  rw [empty,measure_empty] at e
  simpa only [Function.comp_def,measureReal_def,ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp e

/-- At the first level of mass at most half the preceding level has mass above half. -/
theorem crossing (μ : Measure X) [IsProbabilityMeasure μ] (m : Measurable u) :
    ∃ k, μ.real (level u k) ≤ 1/2 ∧ 1/2 < μ.real (level u (k-1)) := by
  have up : Tendsto (fun n : ℕ => μ.real (level u n)) atTop (𝓝 0) := by
    apply fade (A := fun n => level u n) (fun n => measurable_level m _)
    · intro i j l x h
      change (i:ℤ) < u x
      change (j:ℤ) < u x at h
      omega
    · apply eq_empty_of_forall_notMem
      intro x hx
      have h : (u x).toNat < u x := mem_iInter.mp hx (u x).toNat
      omega
  have down : Tendsto (fun n : ℕ => μ.real (level u (-(n:ℤ)))ᶜ) atTop (𝓝 0) := by
    apply fade (A := fun n => (level u (-(n:ℤ)))ᶜ) (fun n => (measurable_level m _).compl)
    · intro i j l x h
      change ¬ (-(i:ℤ)) < u x
      change ¬ (-(j:ℤ)) < u x at h
      omega
    · apply eq_empty_of_forall_notMem
      intro x hx
      have h : ¬ -(((-u x).toNat+1 : ℕ) : ℤ) < u x :=
        mem_iInter.mp hx ((-u x).toNat+1)
      omega
  obtain ⟨n,hn⟩ := (up.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))).exists
  obtain ⟨k,hk⟩ := (down.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))).exists
  rw [measureReal_compl (measurable_level m _),probReal_univ] at hk
  have low : ∃ a, ∀ z, μ.real (level u z) ≤ 1/2 → a ≤ z := by
    refine ⟨-(k:ℤ),?_⟩
    intro z hz
    by_contra! lt
    have sub : level u (-(k:ℤ)) ⊆ level u z := fun _ e => lt.trans e
    linarith [measureReal_mono (μ := μ) sub]
  obtain ⟨j,hj,least⟩ := Int.exists_least_of_bdd low ⟨n,hn.le⟩
  exact ⟨j,hj,lt_of_not_ge (fun a => by have := least (j-1) a; omega)⟩

theorem balance {T : X → X} (h : MeasurePreserving T μ μ)
    {R : Set X} (m : MeasurableSet R) :
    μ.real ((T ⁻¹' R) \ R) = μ.real (R \ (T ⁻¹' R)) := by
  let A := T ⁻¹' R
  have b : MeasurableSet (A ∩ R) := (m.preimage h.measurable).inter m
  have e : A \ R = A \ (A ∩ R) := by ext; simp
  have f : R \ A = R \ (A ∩ R) := by ext; simp
  change μ.real (A \ R) = μ.real (R \ A)
  rw [e,f,measureReal_sdiff inter_subset_left b,measureReal_sdiff inter_subset_right b,
    show μ.real A = μ.real R from h.measureReal_preimage m.nullMeasurableSet]

omit [MeasurableSpace X] in
theorem exits (T : X → X) (u : X → ℤ) (k : ℤ) :
    level u k \ (T ⁻¹' level u k) ⊆ failure T u := by
  rintro x ⟨a,b⟩
  change k < u x at a
  change ¬ k < u (T x) at b
  change u (T x) ≤ u x
  omega

theorem symmetric {T : X → X} (h : MeasurePreserving T μ μ)
    (m : Measurable u) (k : ℤ) :
    μ.real ((T ⁻¹' level u k) ∆ level u k) ≤ 2 * μ.real (failure T u) := by
  rw [symmDiff_def]
  refine (measureReal_union_le _ _).trans ?_
  rw [balance h (measurable_level m _),two_mul]
  exact add_le_add (measureReal_mono (exits _ _ _)) (measureReal_mono (exits _ _ _))

theorem jump {T : X → X} (h : MeasurePreserving T μ μ) (m : Measurable u) (k : ℤ) :
    μ.real (level u (k-1)) ≤ μ.real (level u k) + μ.real (failure T u) := by
  let R := level u k
  let D := failure T u ∩ {x | u x = k}
  let U := (T ⁻¹' R) \ R
  let V := R \ (T ⁻¹' R)
  have sub : level u (k-1) ⊆ R ∪ (U ∪ D) := by
    intro x hx
    change k-1 < u x at hx
    change k < u x ∨ (k < u (T x) ∧ ¬ k < u x) ∨ (u (T x) ≤ u x ∧ u x = k)
    omega
  have md : MeasurableSet D :=
    (measurableSet_le (m.comp h.measurable) m).inter (measurableSet_eq_fun m measurable_const)
  have dis : Disjoint V D := by
    apply Set.disjoint_left.mpr
    intro x a b
    have hk : k < u x := a.1
    have he : u x = k := b.2
    omega
  have bound : μ.real (U ∪ D) ≤ μ.real (failure T u) := by
    refine (measureReal_union_le _ _).trans ?_
    rw [show μ.real U = μ.real V from balance h (measurable_level m _),
      ← measureReal_union dis md]
    exact measureReal_mono (union_subset (exits _ _ _) inter_subset_left)
  exact (measureReal_mono sub).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl bound))

/-- Lemma 7. No boundedness or finite range assumption is needed for u. -/
theorem lemma7 (T : Bool → X → X) (h : ∀ b, MeasurePreserving (T b) μ μ) (m : Measurable u) :
    ∃ k : ℤ, |μ.real (level u k) - 1/2| ≤ delta μ T u / 2 ∧
      ∀ b, μ.real ((T b ⁻¹' level u k) ∆ level u k) ≤ 2 * delta μ T u := by
  have bound (b) : μ.real (failure (T b) u) ≤ delta μ T u := by
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  have sym (k b) := (symmetric (h b) m k).trans (mul_le_mul_of_nonneg_left (bound b)
    (by norm_num : (0:ℝ) ≤ 2))
  obtain ⟨k,l,r⟩ := crossing μ m
  by_cases small : 1/2 - μ.real (level u k) ≤ delta μ T u / 2
  · exact ⟨k,abs_le.mpr ⟨by linarith,by linarith⟩,sym k⟩
  · have e := jump (h false) m k
    have a := bound false
    exact ⟨k-1,abs_le.mpr ⟨by linarith,by linarith⟩,sym _⟩

end SubexponentialRanks
