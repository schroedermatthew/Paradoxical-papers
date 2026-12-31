import Paper7.MeetingLimit

/-!
# Paper 7, §15.2. A maximal bound for nested averaging events

For a finite horizon split off the event at the last level. Its
complement is invariant under every earlier translation. The same
argument therefore applies on that complement, charging the original
bad event only once in total.
-/

noncomputable section
open Function Set Classical MeasureTheory Filter Topology
open scoped ENNReal
namespace Paper7.TreeGame.Averaging
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

def hits {m : ℕ} (u : Fin m → Ω → Ω) (B : Set Ω) (z : Ω) :=
  (Finset.univ.filter fun i => u i z ∈ B).card

theorem measurable_hits {m : ℕ} (u : Fin m → Ω → Ω)
    (pres : ∀ i, MeasurePreserving (u i) μ μ) {B : Set Ω} (mb : MeasurableSet B) :
    Measurable (hits u B) := by
  have eq : hits u B = fun z => ∑ i, if u i z ∈ B then (1 : ℕ) else 0 := by
    funext z
    simp [Finset.sum_boole,hits]
  rw [eq]
  exact Finset.univ.measurable_sum fun i _ =>
    measurable_const.ite (mb.preimage (pres i).measurable) measurable_const

theorem charge {m : ℕ} (hm : 0 < m) (u : Fin m → Ω → Ω)
    (pres : ∀ i, MeasurePreserving (u i) μ μ) {B C : Set Ω}
    (mb : MeasurableSet B) (mc : MeasurableSet C)
    (fix : ∀ i z, u i z ∈ C ↔ z ∈ C) (bad : ∀ z ∈ C, m ≤ 2 * hits u B z) :
    μ C ≤ 2 * μ (C ∩ B) := by
  let F := fun i => u i ⁻¹' (C ∩ B)
  have mf (i) : MeasurableSet (F i) := (mc.inter mb).preimage (pres i).measurable
  have bound (z) : C.indicator (fun _ => (m : ℝ≥0∞)) z ≤
      ∑ i, (F i).indicator (fun _ => (2 : ℝ≥0∞)) z := by
    by_cases hz : z ∈ C
    · rw [indicator_of_mem hz]
      simp only [indicator_apply,F,mem_preimage,mem_inter_iff,fix,hz,true_and]
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
      exact_mod_cast bad z hz
    · rw [indicator_of_notMem hz]
      exact bot_le
  have e := lintegral_mono (μ := μ) bound
  rw [lintegral_indicator_const mc,
    lintegral_finsetSum _ (fun i _ => measurable_const.indicator (mf i))] at e
  have eval (i) : (∫⁻ z, (F i).indicator (fun _ => (2 : ℝ≥0∞)) z ∂μ) = 2 * μ (C ∩ B) := by
    rw [lintegral_indicator_const (mf i)]
    exact congrArg (2 * ·) ((pres i).measure_preimage (mc.inter mb).nullMeasurableSet)
  simp only [eval,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  exact (ENNReal.mul_le_mul_iff_right (by exact_mod_cast hm.ne') (ENNReal.natCast_ne_top _)).mp e

variable {m : ℕ → ℕ} (u : (j : ℕ) → Fin (m j) → Ω → Ω)
    (pos : ∀ j, 0 < m j) (pres : ∀ j i, MeasurePreserving (u j i) μ μ)
    {B : Set Ω} (mb : MeasurableSet B)
    (cohere : ∀ j k, j ≤ k → ∀ i z, hits (u k) B (u j i z) = hits (u k) B z)

def high (B : Set Ω) (j : ℕ) : Set Ω := {z | m j < 2 * hits (u j) B z}

include pres mb in
theorem measurable_high (j) : MeasurableSet (high u B j) :=
  measurableSet_lt measurable_const (measurable_const.mul (measurable_hits _ (pres j) mb))

include pos pres mb cohere

theorem finite_bound (N : ℕ) (U : Set Ω) (mu : MeasurableSet U)
    (fix : ∀ j < N, ∀ i z, u j i z ∈ U ↔ z ∈ U) :
    μ (U ∩ ⋃ j ∈ Finset.range N, high u B j) ≤ 2 * μ (U ∩ B) := by
  induction N generalizing U with
  | zero => simp
  | succ N ih =>
    let C := high u B N
    have mc : MeasurableSet C := measurable_high u pres mb N
    have stable (j) (hj : j ≤ N) (i z) : u j i z ∈ C ↔ z ∈ C := by
      simp only [C,high,mem_ofPred_eq,cohere j N hj]
    have e := charge (pos N) (u N) (pres N) mb (mu.inter mc)
      (fun i z => and_congr (fix N (by omega) i z) (stable _ le_rfl i z))
      (fun z hz => le_of_lt hz.2)
    have h := ih (U \ C) (mu.diff mc)
      (fun j hj i z => and_congr (fix j (by omega) i z) (not_congr (stable j hj.le i z)))
    let A := ⋃ j ∈ Finset.range N, high u B j
    have sub : U ∩ (⋃ j ∈ Finset.range (N+1), high u B j) ⊆
        (U ∩ C) ∪ ((U \ C) ∩ A) := by
      rintro z ⟨hz,hz'⟩
      by_cases hc : z ∈ C
      · exact .inl ⟨hz,hc⟩
      obtain ⟨j,hj,he⟩ := mem_iUnion₂.mp hz'
      have ne : j ≠ N := fun eq => hc (by rwa [eq] at he)
      exact .inr ⟨⟨hz,hc⟩,mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr
        (by have := Finset.mem_range.mp hj; omega),he⟩⟩
    refine (measure_mono sub).trans ((measure_union_le _ _).trans ((add_le_add e h).trans ?_))
    have dis : Disjoint (U ∩ C ∩ B) ((U \ C) ∩ B) := by
      exact Set.disjoint_left.mpr fun _ a b => b.1.2 a.1.2
    rw [← mul_add,← measure_union dis ((mu.diff mc).inter mb)]
    exact mul_le_mul_right (measure_mono (by grind)) _

theorem maximal : μ (⋃ j, high u B j) ≤ 2 * μ B := by
  rw [measure_iUnion_eq_iSup_accumulate]
  apply iSup_le
  intro N
  have h := finite_bound u pos pres mb cohere (N+1) univ MeasurableSet.univ
    (fun _ _ _ _ => iff_of_true trivial trivial)
  rw [univ_inter,univ_inter] at h
  refine (measure_mono ?_).trans h
  intro z hz
  obtain ⟨j,hj,e⟩ := mem_iUnion₂.mp hz
  exact mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le hj),e⟩

end Paper7.TreeGame.Averaging
