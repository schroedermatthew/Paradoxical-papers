import Paper11.Circulation
import Paper11.LemmaNineteen
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Paper 11: the loads on the set `L` (Section 12)

A Borel load that covers a side gives a circulation. It is orthogonal to the differences of the potentials of Lemma 19. So on `L` the combination of the loads of the arms with the
coefficients `c_j` vanishes almost everywhere, and the first `n` arms have the total load `k / q`.
-/

namespace Paper11

open Set Function Topology MeasureTheory Paper3 PartialForests BlockTreeSpec Charges
open scoped ENNReal

/-- **A bounded function whose integrals over all clopen sets vanish** is zero almost everywhere. -/
theorem ae_zero_of_clopen {W : Type*} [TopologicalSpace W] [CompactSpace W] [T2Space W] [TotallyDisconnectedSpace W] [SecondCountableTopology W] [MeasurableSpace W] [BorelSpace W]
    {μ : Measure W} [IsFiniteMeasure μ] {g : W → ℝ} (hg : Measurable g) (hgi : Integrable g μ) (h : ∀ R, IsClopen R → ∫ x in R, g x ∂μ = 0) : ∀ᵐ x ∂μ, g x = 0 := by
  have hp : Measurable fun x => ENNReal.ofReal (g x) := ENNReal.measurable_ofReal.comp hg
  have hn : Measurable fun x => ENNReal.ofReal (-g x) := ENNReal.measurable_ofReal.comp hg.neg
  have hfin : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≠ ∞ := hgi.lintegral_lt_top.ne
  have : IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (g x)) := isFiniteMeasure_withDensity hfin
  -- the positive and the negative part agree on all clopen sets
  have h1 : (μ.withDensity fun x => ENNReal.ofReal (g x)) = μ.withDensity fun x => ENNReal.ofReal (-g x) := by
    refine measure_ext_clopen fun R hR => ?_
    rw [withDensity_apply _ hR.1.measurableSet, withDensity_apply _ hR.1.measurableSet]
    have h2 := h R hR
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hgi.integrableOn, sub_eq_zero] at h2
    exact (ENNReal.toReal_eq_toReal_iff' hgi.integrableOn.lintegral_lt_top.ne hgi.neg.integrableOn.lintegral_lt_top.ne).1 h2
  filter_upwards [(withDensity_eq_iff hp.aemeasurable hn.aemeasurable hfin).1 h1] with x hx
  rcases le_total 0 (g x) with h3 | h3
  · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.2 h3), ENNReal.ofReal_eq_zero] at hx
    exact le_antisymm hx h3
  · rw [ENNReal.ofReal_of_nonpos h3, eq_comm, ENNReal.ofReal_eq_zero, neg_nonpos] at hx
    exact le_antisymm h3 hx

namespace Star

variable {p : Par} {n q : ℕ} (X : Star p n q) (θ : X.Choices)

theorem preserved : Preserved (X.sys θ) X.sideV X.vol := ⟨X.top_sys θ, X.sideV_lc, (X.paint θ).changes, X.measurePreserving_t θ⟩

/-- **An almost everywhere perfect load**: a Borel load, bounded by `k`, whose sums are `k` almost everywhere. Every Borel load that covers a side is of this kind. -/
structure AePerfect (θ : X.Choices) (k : ℕ) (f : Names p → X.V → ℕ) : Prop extends IsLoad (X.sys θ) f where
  le : ∀ i v, f i v ≤ k
  meas : ∀ i, Measurable (f i)
  total : ∀ᵐ v ∂X.vol, ∑ i, f i v = k

/-- A Borel load that covers a side is almost everywhere perfect (Section 2.2). -/
theorem aePerfect_of_covers {s : Bool} {k : ℕ} {f : Names p → X.V → ℕ} (hf : Covers (X.sys θ) X.sideV s k f) (hb : ∀ i, Measurable (f i)) : X.AePerfect θ k f :=
  ⟨hf.toIsLoad, hf.le (X.preserved θ).changes, hb, (X.preserved θ).ae_total (by have h := p.three_le; omega) (X.card_act θ) hf hb⟩

open Classical in
/-- The circulation of a load: `d l(e) - k` on every edge. -/
noncomputable def dev (f : Names p → X.V → ℕ) (k : ℕ) (i : Names p) (v : X.V) : ℝ := if v ∈ (X.sys θ).act i then (p.d : ℝ) * f i v - k else 0

section Load

variable {θ} {k : ℕ} {f : Names p → X.V → ℕ} (hf : X.AePerfect θ k f)

theorem dev_of_mem {i : Names p} {v : X.V} (h : v ∈ (X.sys θ).act i) : X.dev θ f k i v = (p.d : ℝ) * f i v - k := ite_eq_left h
theorem dev_of_notMem {i : Names p} {v : X.V} (h : v ∉ (X.sys θ).act i) : X.dev θ f k i v = 0 := ite_eq_right h

include hf

theorem measurable_dev (i : Names p) : Measurable (X.dev θ f k i) := by
  classical
  exact Measurable.ite ((X.top_sys θ).clopen i).1.measurableSet (((measurable_from_nat.comp (hf.meas i)).const_mul _).sub_const _) measurable_const

theorem dev_bound (i : Names p) (v : X.V) : |X.dev θ f k i v| ≤ p.d * k := by
  have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hd : (1 : ℝ) ≤ p.d := by have h := p.three_le; exact_mod_cast (by omega : 1 ≤ p.d)
  by_cases h : v ∈ (X.sys θ).act i
  · rw [X.dev_of_mem h]
    have h1 : (f i v : ℝ) ≤ k := by exact_mod_cast hf.le i v
    have h2 : (0 : ℝ) ≤ f i v := Nat.cast_nonneg _
    have h3 : (k : ℝ) ≤ p.d * k := le_mul_of_one_le_left h0 hd
    have h4 : (p.d : ℝ) * f i v ≤ p.d * k := by gcongr
    have h5 : 0 ≤ (p.d : ℝ) * f i v := by positivity
    rw [abs_le]; constructor <;> linarith
  · rw [X.dev_of_notMem h, abs_zero]; positivity

theorem dev_inv (i : Names p) {v : X.V} (h : v ∈ (X.sys θ).act i) : X.dev θ f k i ((X.sys θ).t i v) = X.dev θ f k i v := by
  rw [X.dev_of_mem h, X.dev_of_mem (Sys.t_mem h), hf.inv i v h]

/-- The incident sums are zero almost everywhere. -/
theorem dev_sum : ∀ᵐ v ∂X.vol, ∑ i, X.dev θ f k i v = 0 := by
  classical
  filter_upwards [hf.total] with v hv
  have h1 : ∀ i, X.dev θ f k i v = (p.d : ℝ) * f i v - (if v ∈ (X.sys θ).act i then 1 else 0) * k := fun i => by
    by_cases h : v ∈ (X.sys θ).act i
    · rw [X.dev_of_mem h, ite_eq_left h, one_mul]
    · rw [X.dev_of_notMem h, ite_eq_right h, hf.off i v h]; simp
  have h2 : ∑ i, (if v ∈ (X.sys θ).act i then (1 : ℝ) else 0) = p.d := by
    have h := X.card_act θ v
    rw [Finset.card_filter] at h
    exact_mod_cast h
  have h3 : ∑ i, (f i v : ℝ) = k := by rw [← hv]; push_cast; rfl
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, h2, h3, sub_self]

/-! ### The arms in formula (12) -/

omit hf in
theorem act_side0 (j : Fin p.d) : (X.sys θ).act (armName false j) ∩ {v | X.sideV v = false} = range (X.ce false) := by
  rw [act_arm]
  ext v
  constructor
  · rintro ⟨h | ⟨c, -, rfl⟩, h2⟩
    · exact h
    · exact absurd h2 (by rw [mem_ofPred_eq, sideV_la]; decide)
  · rintro ⟨c, rfl⟩; exact ⟨Or.inl ⟨c, rfl⟩, rfl⟩

omit hf in
theorem act_side1 (j : Fin p.d) : (X.sys θ).act (armName true j) ∩ {v | X.sideV v = true} = range (X.ce true) := by
  rw [act_arm]
  ext v
  constructor
  · rintro ⟨h | ⟨c, -, rfl⟩, h2⟩
    · exact h
    · exact absurd h2 (by rw [mem_ofPred_eq, sideV_la]; decide)
  · rintro ⟨c, rfl⟩; exact ⟨Or.inl ⟨c, rfl⟩, rfl⟩

/-- **Formula (12) on the arms**: only the arms contribute for a potential that is constant on the slices, and the arms at side `1` contribute with the opposite sign. -/
theorem formula12_arms {P : X.V → ℝ} (hP : IsLocallyConstant P) (hPs : X.SliceConst P) :
    ∑ j, ∫ v in range (X.ce false), X.dev θ f k (armName false j) v * (P ((X.sys θ).t (armName false j) v) - P v) ∂X.vol =
      ∑ j, ∫ v in range (X.ce true), X.dev θ f k (armName true j) v * (P ((X.sys θ).t (armName true j) v) - P v) ∂X.vol := by
  have hpr := X.preserved θ
  obtain ⟨D, hD⟩ : ∃ D, ∀ v, |P v| ≤ D := by
    obtain ⟨D, hD⟩ := (hP.range_finite.image abs).bddAbove
    exact ⟨D, fun v => hD ⟨_, ⟨v, rfl⟩, rfl⟩⟩
  have h1 := hpr.formula12 (X.measurable_dev hf) (X.dev_bound hf) (fun i v hv => X.dev_of_notMem hv) (fun i v hv => X.dev_inv hf i hv) (X.dev_sum hf)
    hP.continuous.measurable hD
  -- the inherited edges
  have h2 : ∀ i, ∫ v in {v | X.sideV v = false}, X.dev θ f k (.inl (.inl i)) v * (P ((X.sys θ).t (.inl (.inl i)) v) - P v) ∂X.vol = 0 := fun i => by
    refine integral_eq_zero_of_ae (ae_of_all _ fun v => ?_)
    change X.dev θ f k (.inl (.inl i)) v * _ = 0
    by_cases hv : v ∈ (X.sys θ).act (.inl (.inl i))
    · obtain ⟨⟨y, ω⟩, -, rfl⟩ := id hv
      obtain ⟨H, hH⟩ := hPs
      rw [show (X.sys θ).t (.inl (.inl i)) (X.up (y, ω)) = X.up (X.J.sys.t i y, ω) from X.base_up i y ω, hH, hH, sub_self, mul_zero]
    · rw [X.dev_of_notMem hv, zero_mul]
  rw [sum_names, Finset.sum_eq_zero fun i _ => h2 i, zero_add, Fintype.sum_bool] at h1
  -- the arms at side `0`
  have h3 : ∀ j, ∫ v in {v | X.sideV v = false}, X.dev θ f k (armName false j) v * (P ((X.sys θ).t (armName false j) v) - P v) ∂X.vol =
      ∫ v in range (X.ce false), X.dev θ f k (armName false j) v * (P ((X.sys θ).t (armName false j) v) - P v) ∂X.vol := fun j => by
    rw [hpr.integral_side (armName false j) false fun v hv => by rw [X.dev_of_notMem hv, zero_mul], X.act_side0 j]
  -- the arms at side `1`
  have h4 : ∀ j, ∫ v in {v | X.sideV v = false}, X.dev θ f k (armName true j) v * (P ((X.sys θ).t (armName true j) v) - P v) ∂X.vol =
      -∫ v in range (X.ce true), X.dev θ f k (armName true j) v * (P ((X.sys θ).t (armName true j) v) - P v) ∂X.vol := fun j => by
    rw [hpr.integral_side (armName true j) false fun v hv => by rw [X.dev_of_notMem hv, zero_mul], show false = !true from rfl,
      ← hpr.integral_move (armName true j) true fun v => X.dev θ f k (armName true j) v * (P ((X.sys θ).t (armName true j) v) - P v), X.act_side1 j, ← integral_neg]
    refine setIntegral_congr_fun (X.emb_ce true).isClopen_range.1.measurableSet fun v hv => ?_
    have hv' : v ∈ (X.sys θ).act (armName true j) := by rw [act_arm]; exact Or.inl hv
    change X.dev θ f k (armName true j) ((X.sys θ).t (armName true j) v) * (P ((X.sys θ).t (armName true j) ((X.sys θ).t (armName true j) v)) - P ((X.sys θ).t (armName true j) v)) = _
    rw [X.dev_inv hf _ hv', Sys.t_t]; ring
  rw [Finset.sum_congr rfl fun j _ => h3 j, Finset.sum_congr rfl fun j _ => h4 j, Finset.sum_neg_distrib] at h1
  linarith

end Load

end Star

end Paper11
