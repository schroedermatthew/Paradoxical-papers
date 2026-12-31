import InvariantSampling.Weights
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Theorem C, §5 after (3)

Number paper times and row indices from zero, so that the first H entries have
indices in range H.  The expected tail after H entries is one minus the sum of
their expectations.  Choose a least positive cutoff uniformly over the class,
then apply Markov and Borel–Cantelli for one fixed point.  The positive measure
of successful outcomes for one fixed pair suffices.
-/

open MeasureTheory Filter
open scoped ENNReal

namespace InvariantSampling

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
  {E : Setoid X} {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace Scheme

variable (W : Scheme E μ)

/-- A single weight has a well-defined expectation, since it lies in [0,1]. -/
theorem integrableWeight (k j : ℕ) (x : X) :
    Integrable (fun ω => W.w k j ω x) μ := by
  refine (integrable_const (1 : ℝ)).mono' ?_ (.of_forall fun ω => ?_)
  · exact ((W.measurable k j).comp measurable_prodMk_right).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (W.nonneg k j ω x)]
    exact ((W.total k ω x).summable.le_tsum j (fun i _ => W.nonneg k i ω x)).trans_eq
      (W.total k ω x).tsum_eq

/-- Expected weights form a probability row. -/
theorem meanWeightsSeries (k : ℕ) (x : X) :
    HasSum (fun j => ∫ ω, W.w k j ω x ∂μ) 1 := by
  have h : (fun ω => ∑' j, W.w k j ω x) = fun _ => (1 : ℝ) :=
    funext fun ω => (W.total k ω x).tsum_eq
  have hs := hasSum_integral_of_dominated_convergence
    (μ := μ) (F := fun j ω => W.w k j ω x) (f := fun _ => (1 : ℝ))
    (fun j ω => W.w k j ω x)
    (fun j => (W.integrableWeight k j x).aestronglyMeasurable)
    (fun j => .of_forall fun ω => (Real.norm_of_nonneg (W.nonneg k j ω x)).le)
    (.of_forall fun ω => (W.total k ω x).summable)
    (by rw [h]; exact integrable_const _) (.of_forall fun ω => W.total k ω x)
  simpa using hs

/-- The paper's expected tail, in the complementary form used by Scheme.tight. -/
theorem meanTail_eq (k H : ℕ) (x : X) :
    (∑' j, ∫ ω, W.w k (j + H) ω x ∂μ) =
      1 - ∑ j ∈ Finset.range H, ∫ ω, W.w k j ω x ∂μ :=
  ((hasSum_nat_add_iff' H).2 (W.meanWeightsSeries k x)).tsum_eq

/-- Total mass in the tails of the first m probability vectors. -/
def blockTail (m H : ℕ) (ω : Ω) (x : X) : ℝ :=
  ∑ k ∈ Finset.range m, (1 - ∑ j ∈ Finset.range H, W.w k j ω x)

omit [IsProbabilityMeasure μ] in
private theorem tail_nonneg (k H : ℕ) (ω : Ω) (x : X) :
    0 ≤ 1 - ∑ j ∈ Finset.range H, W.w k j ω x := by
  apply sub_nonneg.mpr
  exact ((W.total k ω x).summable.sum_le_tsum _ (fun j _ => W.nonneg k j ω x)).trans_eq
    (W.total k ω x).tsum_eq

omit [IsProbabilityMeasure μ] in
theorem blockTail_nonneg (m H : ℕ) (ω : Ω) (x : X) : 0 ≤ W.blockTail m H ω x :=
  Finset.sum_nonneg fun k _ => W.tail_nonneg k H ω x

theorem integrable_blockTail (m H : ℕ) (x : X) :
    Integrable (fun ω => W.blockTail m H ω x) μ := by
  refine integrable_finsetSum (Finset.range m)
    (f := fun k ω => 1 - ∑ j ∈ Finset.range H, W.w k j ω x) fun k _ => ?_
  have hi : Integrable (fun ω => ∑ j ∈ Finset.range H, W.w k j ω x) μ :=
    integrable_finsetSum _ fun j _ => W.integrableWeight k j x
  exact (integrable_const (1 : ℝ)).sub hi

/-- Integrating the finite sum recovers exactly the expression in the cutoff test. -/
theorem integral_blockTail (m H : ℕ) (x : X) :
    (∫ ω, W.blockTail m H ω x ∂μ) =
      ∑ k ∈ Finset.range m, (1 - ∑ j ∈ Finset.range H, ∫ ω, W.w k j ω x ∂μ) := by
  have hi (k : ℕ) : Integrable (fun ω => ∑ j ∈ Finset.range H, W.w k j ω x) μ :=
    integrable_finsetSum _ fun j _ => W.integrableWeight k j x
  unfold blockTail
  rw [integral_finsetSum (Finset.range m)
    (f := fun k ω => 1 - ∑ j ∈ Finset.range H, W.w k j ω x)
    (fun k _ => (integrable_const (1 : ℝ)).sub (hi k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_sub (integrable_const _) (hi k)]
  rw [integral_finsetSum _ (fun j _ => W.integrableWeight k j x)]
  simp

/-- Borel dependence on the point, by integrating over the first coordinate. -/
theorem measurable_meanTail (m H : ℕ) :
    Measurable (fun x => ∫ ω, W.blockTail m H ω x ∂μ) := by
  have h : Measurable (Function.uncurry (W.blockTail m H)) := by
    unfold Function.uncurry blockTail
    refine Finset.measurable_fun_sum _ fun k _ => measurable_const.sub ?_
    exact Finset.measurable_fun_sum (Finset.range H) fun j _ => W.measurable k j
  exact (h.stronglyMeasurable.integral_prod_left (μ := μ)).measurable

/-- Tightness for m separate rows gives one cutoff working for their sum. -/
theorem exists_blockTail (m : ℕ) (hm : 0 < m) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℕ, 0 < H ∧ ∀ z, E.r x z → (∫ ω, W.blockTail m H ω z ∂μ) < ε := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  choose J hJ using fun k => W.tight k x (ε / m) (div_pos hε hm')
  let H := (Finset.range m).sup J + 1
  refine ⟨H, Nat.succ_pos _, fun z hxz => ?_⟩
  rw [W.integral_blockTail]
  have hpart (k : ℕ) (hk : k ∈ Finset.range m) :
      1 - (∑ j ∈ Finset.range H, ∫ ω, W.w k j ω z ∂μ) < ε / m := by
    have hle : J k ≤ H := (Finset.le_sup (f := J) hk).trans (Nat.le_succ _)
    have hsum : (∑ j ∈ Finset.range (J k), ∫ ω, W.w k j ω z ∂μ) ≤
        ∑ j ∈ Finset.range H, ∫ ω, W.w k j ω z ∂μ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
        fun j _ _ => integral_nonneg fun ω => W.nonneg k j ω z
    linarith only [hsum, hJ k z hxz]
  have hne : (Finset.range m).Nonempty := ⟨0, Finset.mem_range.mpr hm⟩
  calc
    _ < ∑ _k ∈ Finset.range m, ε / m := Finset.sum_lt_sum_of_nonempty hne hpart
    _ = ε := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hm'.ne']

/-- Supremum in the cutoff test, including all representatives of a class. -/
noncomputable def classTail (m H : ℕ) (x : X) : ℝ :=
  sSup ((fun z => ∫ ω, W.blockTail m H ω z ∂μ) '' {z | E.r x z})

omit [IsProbabilityMeasure μ] in
theorem classTail_congr (m H : ℕ) {x y : X} (hxy : E.r x y) :
    W.classTail m H x = W.classTail m H y := by
  have he : {z | E.r x z} = {z | E.r y z} :=
    Set.ext fun _ => ⟨E.trans (E.symm hxy), E.trans hxy⟩
  unfold classTail
  rw [he]

/-- Enumeration turns the class supremum into a countable Borel supremum. -/
theorem measurable_classTail (T : ℕ → X → X) (hT : ∀ i, Measurable (T i))
    (henum : ∀ x y, E.r x y ↔ ∃ i, T i x = y) (m H : ℕ) :
    Measurable (W.classTail m H) := by
  have he : W.classTail m H = fun x => ⨆ i, ∫ ω, W.blockTail m H ω (T i x) ∂μ := by
    funext x
    unfold classTail iSup
    congr 1
    ext r
    constructor
    · rintro ⟨z, hxz, rfl⟩
      obtain ⟨i, rfl⟩ := (henum x z).mp hxz
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨T i x, (henum _ _).mpr ⟨i, rfl⟩, rfl⟩
  rw [he]
  exact Measurable.iSup fun i => (W.measurable_meanTail m H).comp (hT i)

theorem mean_le_classTail (m H : ℕ) (x : X) :
    (∫ ω, W.blockTail m H ω x ∂μ) ≤ W.classTail m H x := by
  unfold classTail
  refine le_csSup ?_ ⟨x, E.refl x, rfl⟩
  refine ⟨(m : ℝ), ?_⟩
  rintro _ ⟨z, _, rfl⟩
  change (∫ ω, W.blockTail m H ω z ∂μ) ≤ (m : ℝ)
  rw [W.integral_blockTail]
  calc
    _ ≤ ∑ _k ∈ Finset.range m, (1 : ℝ) :=
      Finset.sum_le_sum fun k _ =>
        sub_le_self _ (Finset.sum_nonneg fun j _ => integral_nonneg fun ω => W.nonneg k j ω z)
    _ = m := by simp

/-- The invariant Borel function H of §5 is the least positive cutoff
with strict uniform control of the sum of the expected tails. -/
theorem invariantCutoff (T : ℕ → X → X) (hT : ∀ i, Measurable (T i))
    (henum : ∀ x y, E.r x y ↔ ∃ i, T i x = y)
    (m : ℕ) (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : X → ℕ, Measurable H ∧ (∀ x y, E.r x y → H x = H y) ∧
      ∀ x, IsLeast {J | 0 < J ∧ W.classTail m J x < ε} (H x) := by
  classical
  let ok (x : X) (J : ℕ) := 0 < J ∧ W.classTail m J x < ε
  have hex (x : X) : ∃ H, ok x H := by
    obtain ⟨H, hH, hall⟩ := W.exists_blockTail m hm x (half_pos hε)
    refine ⟨H, hH, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
    unfold classTail
    refine csSup_le ⟨_, x, E.refl x, rfl⟩ ?_
    rintro _ ⟨z, hxz, rfl⟩
    exact (hall z hxz).le
  have hmeas (J : ℕ) : MeasurableSet {x | ok x J} :=
    (MeasurableSet.const _).inter
      (measurableSet_lt (W.measurable_classTail T hT henum m J) measurable_const)
  refine ⟨fun x => Nat.find (hex x), measurable_find hex hmeas, ?_, fun x => ?_⟩
  · intro x y hxy
    exact Nat.find_congr' fun {J} => by simp only [ok, W.classTail_congr m J hxy]
  · exact ⟨Nat.find_spec (hex x), fun _ h => Nat.find_min' (hex x) h⟩

/-- §5. Markov's inequality bounds the probability of a total tail of at
least one half by twice its mean. This event contains every individual
tail exceeding one half. -/
theorem tail_markov (m H : ℕ) (x : X) (δ : ℝ)
    (h : (∫ ω, W.blockTail m H ω x ∂μ) < δ / 2) :
    μ {ω | (1:ℝ) / 2 ≤ W.blockTail m H ω x} < ENNReal.ofReal δ := by
  have hle := mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun ω => W.blockTail_nonneg m H ω x) (W.integrable_blockTail m H x) (1/2)
  have hreal : μ.real {ω | (1:ℝ) / 2 ≤ W.blockTail m H ω x} < δ := by
    linarith only [hle, h]
  rw [← ofReal_measureReal (measure_ne_top μ {ω | (1:ℝ) / 2 ≤ W.blockTail m H ω x})]
  exact (ENNReal.ofReal_lt_ofReal_iff (measureReal_nonneg.trans_lt hreal)).mpr hreal

/-- §5. Almost surely, for all large n, the first mₙ vectors each give
their initial segment of length Hₙ at least half of their mass. -/
theorem blockTail_ae (m H : ℕ → ℕ) (x : X)
    (h : ∀ n, (∫ ω, W.blockTail (m n) (H n) ω x ∂μ) < (1/2 : ℝ)^(n+1) / 2) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ k ∈ Finset.range (m n),
      (1:ℝ) / 2 ≤ ∑ j ∈ Finset.range (H n), W.w k j ω x := by
  let bad (n : ℕ) := {ω | (1:ℝ) / 2 ≤ W.blockTail (m n) (H n) ω x}
  have hbad (n : ℕ) : μ (bad n) ≤ ENNReal.ofReal ((1/2 : ℝ)^(n+1)) :=
    (W.tail_markov _ _ x _ (h n)).le
  have hs : Summable (fun n : ℕ => (1/2 : ℝ)^(n+1)) := by
    simpa only [pow_succ] using summable_geometric_two.mul_right ((1:ℝ)/2)
  have ht : (∑' n, μ (bad n)) ≠ ∞ :=
    ((tsum_le_tsum (f := fun n => μ (bad n))
      (g := fun n => ENNReal.ofReal ((1/2 : ℝ)^(n+1))) hbad).trans_lt hs.tsum_ofReal_lt_top).ne
  refine (ae_eventually_notMem ht).mono fun ω hω => ?_
  refine hω.mono fun n hn k hk => ?_
  have hlt : W.blockTail (m n) (H n) ω x < 1/2 := lt_of_not_ge hn
  have hsingle : 1 - (∑ j ∈ Finset.range (H n), W.w k j ω x) ≤
      W.blockTail (m n) (H n) ω x :=
    Finset.single_le_sum (f := fun i => 1 - ∑ j ∈ Finset.range (H n), W.w i j ω x)
      (fun i _ => W.tail_nonneg i (H n) ω x) hk
  linarith only [hlt, hsingle]

end Scheme

/-- §5. Choose an initial block long enough to amplify any positive loss,
even if the loss decreases very rapidly at zero. -/
private theorem exists_block_length (Φ : ℝ → ℝ) (hpos : ∀ t, 0 < t → 0 < Φ t)
    (n : ℕ) : ∃ m : ℕ, 0 < m ∧
      (n : ℝ) + 1 ≤ m * Φ ((1/2) / ((n : ℝ) + 1)) := by
  have hp := hpos ((1/2) / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt (((n : ℝ) + 1) / Φ ((1/2) / ((n : ℝ) + 1)))
  exact ⟨m, Nat.cast_pos.mp ((div_pos (by positivity) hp).trans hm), (div_le_iff₀ hp).mp hm.le⟩

namespace Scheme

variable (W : Scheme E μ)

omit [IsProbabilityMeasure μ] in
/-- §5. When uₙ exceeds the cutoff H and each short initial segment
has mass at least a half, (3) forces the partial sum to be at least n+1. -/
private theorem block_loss (Φ : ℝ → ℝ) (hmono : Monotone Φ)
    (d : ℕ → ℝ) (x : X) (ω : Ω) {n m H u : ℕ}
    (hm : (n : ℝ) + 1 ≤ m * Φ ((1/2) / ((n : ℝ) + 1)))
    (hlower : ∀ k, (∑ j ∈ Finset.range u, W.w k j ω x) / ((n : ℝ) + 1) ≤ d k)
    (hgood : ∀ k ∈ Finset.range m, (1:ℝ) / 2 ≤ ∑ j ∈ Finset.range H, W.w k j ω x)
    (hu : H < u) :
    (n : ℝ) + 1 ≤ ∑ k ∈ Finset.range m, Φ (d k) := by
  calc
    _ ≤ m * Φ ((1/2) / ((n : ℝ) + 1)) := hm
    _ = ∑ _k ∈ Finset.range m, Φ ((1/2) / ((n : ℝ) + 1)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun k hk => hmono (le_trans ?_ (hlower k))
      refine div_le_div_of_nonneg_right ((hgood k hk).trans ?_) (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hu.le)
        fun j _ _ => W.nonneg k j ω x

/-- The random and deterministic estimates are used only for one fixed
pair (x,y). No common successful outcome for different pairs is needed. -/
private theorem eventual_bound_at_pair
    (Φ : ℝ → ℝ) (hmono : Monotone Φ) (hzero : Φ 0 = 0)
    (x : X) (u m H : ℕ → ℕ) (d : ℕ → Ω → ℝ)
    (hm : ∀ n : ℕ, (n : ℝ) + 1 ≤ (m n : ℝ) * Φ ((1/2) / ((n : ℝ) + 1)))
    (hcut : ∀ n, (∫ ω, W.blockTail (m n) (H n) ω x ∂μ) < (1/2 : ℝ)^(n+1) / 2)
    (hsucc : 0 < μ {ω | Summable fun k => Φ (d k ω)})
    (hlower : ∀ n k ω, (∑ j ∈ Finset.range (u n), W.w k j ω x) / ((n : ℝ) + 1) ≤ d k ω) :
    ∀ᶠ n in atTop, u n ≤ H n := by
  obtain ⟨ω, hω, hg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hsucc.ne'
    (ae_restrict_of_ae (W.blockTail_ae m H x hcut))
  change Summable (fun k => Φ (d k ω)) at hω
  have hnonneg (k : ℕ) : 0 ≤ Φ (d k ω) := by
    refine hzero.symm.le.trans (hmono (le_trans ?_ (hlower 0 k ω)))
    exact div_nonneg (Finset.sum_nonneg fun j _ => W.nonneg k j ω x) (by positivity)
  have ht : ∀ᶠ n : ℕ in atTop, (∑' k, Φ (d k ω)) < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [hg, ht] with n hn hlarge
  by_contra! hu
  have hb := W.block_loss Φ hmono (fun k => d k ω) x ω (hm n)
    (fun k => hlower n k ω) hn hu
  have hs := hω.sum_le_tsum (Finset.range (m n)) (fun k _ => hnonneg k)
  exact (not_lt_of_ge (hb.trans hs)) (hlarge.trans (lt_add_one _))

end Scheme

/-- Theorem C, converse after (3). If all related pairs have positive
success probability, the encoded delays have one invariant Borel eventual
upper bound. On classes with identically zero delays every cutoff suffices. -/
theorem averaging_bound (T : ℕ → X → X) (hT : ∀ i, Measurable (T i))
    (henum : ∀ x y, E.r x y ↔ ∃ i, T i x = y)
    (u : ℕ → X → ℕ) (W : Scheme E μ)
    (Φ : ℝ → ℝ) (hmono : Monotone Φ) (hpos : ∀ t, 0 < t → 0 < Φ t) (hzero : Φ 0 = 0)
    (defect : ℕ → Ω → X → X → ℝ)
    (hsucc : ∀ x y, E.r x y → 0 < μ {ω | Summable fun k => Φ (defect k ω x y)})
    (hlower : ∀ x, (∀ n, u n x = 0) ∨ ∃ y, E.r x y ∧ ∀ n k ω,
      (∑ j ∈ Finset.range (u n x), W.w k j ω x) / ((n : ℝ) + 1) ≤ defect k ω x y) :
    ∃ H : ℕ → X → ℕ, (∀ n, Measurable (H n)) ∧
      (∀ n x y, E.r x y → H n x = H n y) ∧ ∀ x, ∀ᶠ n in atTop, u n x ≤ H n x := by
  choose m hmpos hm using exists_block_length Φ hpos
  choose H hmeas hinv hcut using fun n =>
    W.invariantCutoff T hT henum (m n) (hmpos n)
      (ε := (1/2 : ℝ)^(n+1) / 2) (by positivity)
  refine ⟨H, hmeas, hinv, fun x => ?_⟩
  rcases hlower x with hzeroX | ⟨y, hxy, hl⟩
  · exact .of_forall fun n => (hzeroX n).le.trans (Nat.zero_le _)
  · exact W.eventual_bound_at_pair Φ hmono hzero x (fun n => u n x) m (fun n => H n x)
      (fun k ω => defect k ω x y) hm
      (fun n => (W.mean_le_classTail _ _ x).trans_lt (hcut n x).1.2) (hsucc x y hxy) hl

end InvariantSampling
