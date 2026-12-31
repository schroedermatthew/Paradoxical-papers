import InvariantSampling.Criterion
import InvariantSampling.AtomKernels
import Mathlib.MeasureTheory.Measure.Count

/-!
# Section 6. Row selection on a hyperfinite exhaustion

At time k make a single choice on each class of the kth finite relation.
It need not be invariant under the entire relation.  The first example
uses normalized counting measures on the same finite classes.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal
noncomputable section

namespace InvariantSampling

variable {X : Type} [MeasurableSpace X] {E : Setoid X}

/-- An increasing exhaustion of E by Borel equivalence relations with
finite classes. No uniform size bound, selectors or sizes are supplied. -/
structure FiniteExhaustion (E : Setoid X) where
  H : ℕ → Setoid X
  borel : ∀ k, MeasurableSet {v : X × X | (H k).r v.1 v.2}
  finite : ∀ k x, {y | (H k).r x y}.Finite
  inc : ∀ k x y, (H k).r x y → (H (k+1)).r x y
  covers : ∀ x y, E.r x y ↔ ∃ k, (H k).r x y

namespace FiniteExhaustion

variable (F : FiniteExhaustion E) (a : Enumeration E)
  (r : Rows E) (L : Loss)

theorem sub (k : ℕ) {x y : X} (hxy : (F.H k).r x y) : E.r x y :=
  (F.covers x y).mpr ⟨k, hxy⟩

theorem eventually_related {x y : X} (hxy : E.r x y) :
    ∀ᶠ k in atTop, (F.H k).r x y := by
  obtain ⟨j, hj⟩ := (F.covers _ _).mp hxy
  refine (eventually_ge_atTop j).mono fun k hk => ?_
  induction hk with
  | refl => exact hj
  | @step i _ ih => exact F.inc i x y ih

/-- The loss at all pairs from the same finite class meets the geometric budget. -/
def fits (k : ℕ) (x : X) (j : ℕ) : Prop :=
  ∀ y ∈ {y | (F.H k).r x y}, ∀ z ∈ {z | (F.H k).r x z},
    L.Φ (variation (r.p j y) (r.p j z)) ≤ (1/2 : ℝ)^(k+1)

theorem fits_eventually (hr : Witness r) (k : ℕ) (x : X) :
    ∀ᶠ j in atTop, F.fits r L k x j := by
  refine (eventually_all_finite (F.finite k x)).mpr fun y hy =>
    (eventually_all_finite (F.finite k x)).mpr fun z hz => ?_
  have h := L.cont.tendsto.comp (hr y z (F.sub k ((F.H k).trans ((F.H k).symm hy) hz)))
  rw [L.zero] at h
  exact h.eventually_le_const (by positivity)

private theorem fits_congr {k : ℕ} {x y : X} (hxy : (F.H k).r x y) (j : ℕ) :
    F.fits r L k x j ↔ F.fits r L k y j := by
  have h (z : X) : (F.H k).r x z ↔ (F.H k).r y z :=
    ⟨(F.H k).trans ((F.H k).symm hxy), (F.H k).trans hxy⟩
  simp only [fits, mem_ofPred_eq, h]

variable [StandardBorelSpace X]

include a in
theorem measurable_fits (k j : ℕ) : MeasurableSet {x | F.fits r L k x j} := by
  have he (x : X) : F.fits r L k x j ↔ ∀ i l,
      (F.H k).r x (a.T i x) → (F.H k).r x (a.T l x) →
      L.Φ (variation (r.p j (a.T i x)) (r.p j (a.T l x))) ≤ (1/2 : ℝ)^(k+1) := by
    refine ⟨fun h i l hi hl => h _ hi _ hl, fun h y hy z hz => ?_⟩
    obtain ⟨i, rfl⟩ := (a.covers _ _).mp (F.sub k hy)
    obtain ⟨l, rfl⟩ := (a.covers _ _).mp (F.sub k hz)
    exact h i l hy hz
  have hb (i : ℕ) : MeasurableSet {x | (F.H k).r x (a.T i x)} :=
    (measurable_id.prodMk (a.meas i)) (F.borel k)
  simp only [he, ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun l =>
    (hb i).imp ((hb l).imp ?_)
  exact measurableSet_le (L.mono.measurable.comp
    (measurable_variation ((r.meas j).comp (a.meas i)) ((r.meas j).comp (a.meas l))))
    measurable_const

include a in
/-- §6, final paragraph. The least qualifying index is Borel and constant
on Hₖ-classes. Every related pair eventually has the same indices and the
losses are summable. The hypothesis (1) is absent. -/
theorem local_indices (hr : Witness r) :
    ∃ b : ℕ → X → ℕ, (∀ k, Measurable (b k)) ∧
      (∀ k x, IsLeast {j | F.fits r L k x j} (b k x)) ∧
      (∀ k x y, (F.H k).r x y → b k x = b k y) ∧
      ∀ x y, E.r x y → (∀ᶠ k in atTop, b k x = b k y) ∧
        Summable fun k => L.Φ (variation (r.p (b k x) x) (r.p (b k y) y)) := by
  classical
  have hx (k : ℕ) (x : X) : ∃ j, F.fits r L k x j := (F.fits_eventually r L hr k x).exists
  let b k x := Nat.find (hx k x)
  have hi (k : ℕ) (x y : X) (hxy : (F.H k).r x y) : b k x = b k y :=
    Nat.find_congr' fun {j} => F.fits_congr r L hxy j
  refine ⟨b, fun k => measurable_find (hx k) (F.measurable_fits a r L k),
    fun k x => ⟨Nat.find_spec (hx k x), fun _ h => Nat.find_min' (hx k x) h⟩, hi, ?_⟩
  intro x y hxy
  have hrel := F.eventually_related hxy
  refine ⟨hrel.mono (fun k hk => hi k x y hk), ?_⟩
  have hg : Summable (fun k : ℕ => (1/2 : ℝ)^(k+1)) :=
    (summable_nat_add_iff 1).mpr summable_geometric_two
  apply hg.of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hrel] with k hk
  rw [← hi k x y hk, Real.norm_eq_abs, abs_of_nonneg]
  · exact Nat.find_spec (hx k x) x ((F.H k).refl x) y hk
  · exact L.zero.symm.le.trans (L.mono (variation_range _ _).1)

/- Normalized counting measures give a particularly easy witness. -/

def countingRows (k : ℕ) (x : X) : Measure X :=
  Measure.count.restrict {z | (F.H k).r x z}

theorem counting_supported (k : ℕ) (x : X) :
    ∀ᵐ z ∂F.countingRows k x, E.r x z :=
  (ae_restrict_mem (μ := Measure.count) (F.finite k x).measurableSet).mono
    fun _ hz => F.sub k hz

theorem counting_nonzero (k : ℕ) (x : X) : F.countingRows k x univ ≠ 0 := by
  rw [countingRows, Measure.restrict_apply_univ]
  have h : ({x} : Set X) ⊆ {z | (F.H k).r x z} := singleton_subset_iff.mpr ((F.H k).refl x)
  exact (lt_of_lt_of_le (by rw [Measure.count_singleton]; exact zero_lt_one)
    (measure_mono (μ := Measure.count) h)).ne'

theorem counting_finite (k : ℕ) (x : X) : F.countingRows k x univ ≠ ∞ := by
  rw [countingRows, Measure.restrict_apply_univ]
  exact (Measure.count_apply_lt_top.mpr (F.finite k x)).ne

include a in
theorem measurable_counting (k : ℕ) : Measurable (F.countingRows k) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  let A (i : ℕ) := {x | a.firstIn s i x ∧ (F.H k).r x (a.T i x)}
  have hA (i : ℕ) : MeasurableSet (A i) :=
    (a.measurable_firstIn hs i).inter ((measurable_id.prodMk (a.meas i)) (F.borel k))
  have he : (fun x => F.countingRows k x s) = fun x =>
      ∑' i, (A i).indicator (fun _ => (1 : ℝ≥0∞)) x := by
    funext x
    rw [a.mass_by_first x (F.counting_supported k x) s]
    refine tsum_congr fun i => ?_
    by_cases hi : a.firstIn s i x
    · rw [indicator_of_mem (show x ∈ {v | a.firstIn s i v} from hi)]
      rw [countingRows, Measure.restrict_apply (measurableSet_singleton _)]
      by_cases hr : (F.H k).r x (a.T i x)
      · rw [singleton_inter_of_mem (show a.T i x ∈ {z | (F.H k).r x z} from hr),
          Measure.count_singleton, indicator_of_mem (show x ∈ A i from ⟨hi, hr⟩)]
      · rw [singleton_inter_of_notMem (show a.T i x ∉ {z | (F.H k).r x z} from hr),
          measure_empty, indicator_of_notMem (show x ∉ A i from fun h => hr h.2)]
    · rw [indicator_of_notMem (show x ∉ {v | a.firstIn s i v} from hi),
        indicator_of_notMem (show x ∉ A i from fun h => hi h.1)]
  rw [he]
  exact Measurable.tsum fun i => measurable_const.indicator (hA i)

/-- §6. The probability measure assigning equal mass to each member
of the finite Hₖ-class. -/
def uniformRows (a : Enumeration E) : Rows E where
  p k x := (F.countingRows k x univ)⁻¹ • F.countingRows k x
  meas k := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [smul_apply, smul_eq_mul]
    exact ((Measure.measurable_coe MeasurableSet.univ).comp
      (F.measurable_counting a k)).inv.mul ((Measure.measurable_coe hs).comp
        (F.measurable_counting a k))
  prob k x := by
    constructor
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel (F.counting_nonzero k x)
      (F.counting_finite k x)]
  supported k x := ae_scale (F.counting_supported k x) _

/-- The atom at each point in the class has the reciprocal class size. -/
theorem uniform_atom (k : ℕ) (x z : X) (hxz : (F.H k).r x z) :
    (F.uniformRows a).p k x {z} = ((F.finite k x).toFinset.card : ℝ≥0∞)⁻¹ := by
  change ((F.countingRows k x univ)⁻¹ • F.countingRows k x) {z} = _
  rw [smul_apply, smul_eq_mul, countingRows, Measure.restrict_apply_univ,
    Measure.count_apply_finite _ (F.finite k x), Measure.restrict_apply (measurableSet_singleton z),
    singleton_inter_of_mem (show z ∈ {w | (F.H k).r x w} from hxz), Measure.count_singleton, mul_one]

theorem uniformRows_eventually_eq {x y : X} (hxy : E.r x y) :
    ∀ᶠ k in atTop, (F.uniformRows a).p k x = (F.uniformRows a).p k y := by
  filter_upwards [F.eventually_related hxy] with k hk
  have he : {z | (F.H k).r x z} = {z | (F.H k).r y z} :=
    Set.ext fun _ => ⟨(F.H k).trans ((F.H k).symm hk), (F.H k).trans hk⟩
  simp only [uniformRows, countingRows, he]

theorem uniformRows_eventually_zero {x y : X} (hxy : E.r x y) :
    ∀ᶠ k in atTop, variation ((F.uniformRows a).p k x) ((F.uniformRows a).p k y) = 0 := by
  filter_upwards [F.uniformRows_eventually_eq a hxy] with k hk
  rw [hk]
  exact le_antisymm (variation_le fun _ _ => by simp) (variation_range _ _).1

theorem uniformRows_witness : Witness (F.uniformRows a) :=
  fun _ _ hxy => tendsto_const_nhds.congr'
    ((F.uniformRows_eventually_zero a hxy).mono fun _ h => h.symm)

/-- Taking j = k works for every loss, on every probability space. -/
theorem uniformRows_success {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    Succeeds (F.uniformRows a)
      (deterministic (E := E) μ (fun k _ => k) (fun _ => measurable_const)
        (fun _ _ _ _ => rfl)) L := by
  intro x y hxy
  have hs : Summable (fun k => L.Φ (variation ((F.uniformRows a).p k x)
      ((F.uniformRows a).p k y))) := by
    refine (summable_zero (α := ℝ) (β := ℕ)).congr_atTop ?_
    filter_upwards [F.uniformRows_eventually_zero a hxy] with k hk
    rw [hk, L.zero]
  simp only [defect, deterministic_average]
  simp [hs]

omit [StandardBorelSpace X] in
/-- A deterministic choice bounded on each class at each time is tight.
Thus any summable deterministic choice for a witness defeating all tight
schemes must be unbounded at one fixed time on one class. -/
theorem unbounded_of_failure (hbad : ¬ RandomSuccess r L)
    (b : ℕ → X → ℕ) (mb : ∀ k, Measurable (b k))
    (hs : ∀ x y, E.r x y → Summable fun k =>
      L.Φ (variation (r.p (b k x) x) (r.p (b k y) y))) :
    ∃ k x, ∀ B : ℕ, ∃ z, E.r x z ∧ B ≤ b k z := by
  by_contra! h
  let μ : Measure Unit := Measure.dirac ()
  let : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let W : Scheme E μ :=
    { w := fun k j _ x => if j = b k x then 1 else 0
      measurable := fun k _ => Measurable.ite (measurableSet_eq_fun measurable_const
        ((mb k).comp measurable_snd)) measurable_const measurable_const
      nonneg := fun _ _ _ _ => by split <;> norm_num
      total := fun _ _ _ => hasSum_ite_eq _ _
      tight := by
        intro k x ε hε
        obtain ⟨B, hB⟩ := h k x
        refine ⟨B, fun z hz => ?_⟩
        simp [integral_const, probReal_univ, hB z hz, hε] }
  have havg (k : ℕ) (ω : Unit) (x : X) : average r W k ω x = r.p (b k x) x := by
    ext U hU
    rw [average, Measure.sum_apply _ hU, tsum_eq_single (b k x)]
    · simp [W]
    · intro j hj
      simp [W, hj]
  refine hbad ⟨Unit, inferInstance, inferInstance, μ, inferInstance, W, fun x y hxy => ?_⟩
  simp only [defect, havg]
  simp [hs x y hxy]

include a in
/-- §6. On a nonsmooth hyperfinite relation, the successful local selection
can fail (1). Use the same dichotomy input as in Theorem C. -/
theorem local_selection_not_tight (ge : Menus.GlimmEffros E) (ns : ¬ Menus.Smooth E) :
    ∃ p : Rows E, Witness p ∧ ∀ L : Loss, ∃ b : ℕ → X → ℕ,
      (∀ k, Measurable (b k)) ∧ (∀ k x, IsLeast {j | F.fits p L k x j} (b k x)) ∧
      (∀ k x y, (F.H k).r x y → b k x = b k y) ∧
      (∀ x y, E.r x y → (∀ᶠ k in atTop, b k x = b k y) ∧
        Summable fun k => L.Φ (variation (p.p (b k x) x) (p.p (b k y) y))) ∧
      ∃ k x, ∀ B : ℕ, ∃ z, E.r x z ∧ B ≤ b k z := by
  obtain ⟨p, hp, hbad⟩ := theoremC_uniform a ge ⟨F.uniformRows a, F.uniformRows_witness a⟩ ns
  refine ⟨p, hp, fun L => ?_⟩
  obtain ⟨b, mb, least, same, hs⟩ := F.local_indices a p L hp
  exact ⟨b, mb, least, same, hs,
    unbounded_of_failure p L (hbad L) b mb (fun x y hxy => (hs x y hxy).2)⟩

end FiniteExhaustion

end InvariantSampling
