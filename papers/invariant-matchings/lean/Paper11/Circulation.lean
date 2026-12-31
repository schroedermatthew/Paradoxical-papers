import Paper11.NameLoads
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Paper 11: sums over the edges and invariant measures (Sections 2.2 and 12)

A finite measure is preserved by every named edge on its domain. The sum of a function of the edges has the same integral on the two sides. So the two sides of a regular system have the
same measure, and a Borel load that covers one side has the sum `k` almost everywhere on both sides. Formula (12) says that the products of a circulation with the differences of a
potential have the total integral zero.
-/

namespace Paper11

open Set Function MeasureTheory Paper3 Topology

variable {I X : Type} [Fintype I] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {M : Sys I X} {side : X → Bool} {μ : Measure X}

omit [TopologicalSpace X] [BorelSpace X] in
/-- A bounded measurable function is integrable. -/
theorem integrable_of_bdd [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) {D : ℝ} (h : ∀ x, |f x| ≤ D) : Integrable f μ :=
  (integrable_const D).mono' hf.aestronglyMeasurable (ae_of_all _ h)

/-- The data of this section: a system with clopen domains, a locally constant side function that every edge changes, and a measure that every edge preserves on its domain. -/
structure Preserved (M : Sys I X) (side : X → Bool) (μ : Measure X) : Prop where
  top : M.Top
  side_lc : IsLocallyConstant side
  changes : ∀ i, ∀ x ∈ M.act i, side (M.t i x) = !side x
  pres : ∀ i, MeasurePreserving (M.t i) (μ.restrict (M.act i)) (μ.restrict (M.act i))

namespace Preserved

variable (h : Preserved M side μ)
include h

theorem measurableSet_side (s : Bool) : MeasurableSet {x | side x = s} := (h.side_lc.isClopen_fiber s).1.measurableSet
theorem measurableSet_act (i : I) : MeasurableSet (M.act i) := (h.top.clopen i).1.measurableSet

omit [Fintype I] in
theorem measurableEmbedding (i : I) : MeasurableEmbedding (M.t i) :=
  (⟨⟨M.t i, M.t i, Sys.t_t i, Sys.t_t i⟩, h.top.cont i, h.top.cont i⟩ : X ≃ₜ X).measurableEmbedding

/-- **Change of variables** along an edge. -/
theorem integral_move (i : I) (s : Bool) (g : X → ℝ) : ∫ x in M.act i ∩ {x | side x = s}, g (M.t i x) ∂μ = ∫ x in M.act i ∩ {x | side x = !s}, g x ∂μ := by
  have h1 := (h.pres i).setIntegral_preimage_emb (h.measurableEmbedding i) g {x | side x = !s}
  rw [Measure.restrict_restrict ((h.top.cont i).measurable (h.measurableSet_side _)), Measure.restrict_restrict (h.measurableSet_side _)] at h1
  have h2 : M.t i ⁻¹' {x | side x = !s} ∩ M.act i = M.act i ∩ {x | side x = s} := by
    ext x
    constructor
    · rintro ⟨h3, h4⟩
      have h5 : side (M.t i x) = !s := h3
      rw [h.changes i x h4] at h5
      exact ⟨h4, Bool.not_inj h5⟩
    · rintro ⟨h3, h4⟩
      refine ⟨?_, h3⟩
      change side (M.t i x) = !s
      rw [h.changes i x h3, show side x = s from h4]
  rw [h2, inter_comm {x | side x = !s}] at h1
  exact h1

/-- The integral over a side of a function that vanishes outside the domain of an edge. -/
theorem integral_side (i : I) (s : Bool) {g : X → ℝ} (hg : ∀ x, x ∉ M.act i → g x = 0) : ∫ x in {x | side x = s}, g x ∂μ = ∫ x in M.act i ∩ {x | side x = s}, g x ∂μ := by
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (h.measurableSet_side s) inter_subset_right fun x hx => hg x fun h1 => hx.2 ⟨h1, hx.1⟩

variable [IsFiniteMeasure μ]

/-- **The sum over the edges** of an invariant function has the same integral on the two sides. -/
theorem integral_sum {A : I → X → ℝ} (hA : ∀ i, Measurable (A i)) {D : ℝ} (hD : ∀ i x, |A i x| ≤ D) (hoff : ∀ i x, x ∉ M.act i → A i x = 0)
    (hinv : ∀ i, ∀ x ∈ M.act i, A i (M.t i x) = A i x) (s : Bool) : ∫ x in {x | side x = s}, ∑ i, A i x ∂μ = ∫ x in {x | side x = !s}, ∑ i, A i x ∂μ := by
  rw [integral_finsetSum _ fun i _ => integrable_of_bdd (hA i) (hD i), integral_finsetSum _ fun i _ => integrable_of_bdd (hA i) (hD i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.integral_side i s (hoff i), h.integral_side i _ (hoff i), ← h.integral_move i s]
  exact setIntegral_congr_fun ((h.measurableSet_act i).inter (h.measurableSet_side s)) fun x hx => (hinv i x hx.1).symm

open Classical in
/-- **The two sides of a regular system have the same measure** (Section 2.2). -/
theorem measure_sides {d : ℕ} (hd : 0 < d) (hdeg : ∀ x, (Finset.univ.filter fun i => x ∈ M.act i).card = d) : μ.real {x | side x = false} = μ.real {x | side x = true} := by
  have h1 := h.integral_sum (A := fun i x => if x ∈ M.act i then 1 else 0) (fun i => Measurable.ite (h.measurableSet_act i) measurable_const measurable_const) (D := 1)
    (fun i x => by split_ifs <;> simp) (fun i x hx => ite_eq_right hx) (fun i x hx => by rw [ite_eq_left (Sys.t_mem hx), ite_eq_left hx]) false
  have h2 : ∀ x, ∑ i, (if x ∈ M.act i then (1 : ℝ) else 0) = d := fun x => by rw [← hdeg x, Finset.card_filter]; push_cast; rfl
  simp only [h2] at h1
  rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul] at h1
  exact mul_right_cancel₀ (Nat.cast_ne_zero.2 hd.ne') h1

omit [IsFiniteMeasure μ] h in
/-- The numbers of a load that covers one side are at most `k`. -/
theorem _root_.Paper11.Covers.le {s : Bool} {k : ℕ} {f : I → X → ℕ} (hc : ∀ i, ∀ x ∈ M.act i, side (M.t i x) = !side x) (hf : Covers M side s k f) (i : I) (x : X) : f i x ≤ k := by
  by_cases hx : x ∈ M.act i
  · by_cases hs : side x = s
    · rw [← hf.inv i x hx]
      exact (Finset.single_le_sum (f := fun j => f j (M.t i x)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (hf.target _ (by rw [hc i x hx, hs]))
    · exact (Finset.single_le_sum (f := fun i => f i x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (hf.target _ (Bool.eq_not_of_ne hs))
  · rw [hf.off i x hx]; exact Nat.zero_le _

open Classical in
/-- **A Borel load that covers one side almost everywhere has the sum `k` almost everywhere** (Section 2.2). -/
theorem ae_total_of_ae {d : ℕ} (hd : 0 < d) (hdeg : ∀ x, (Finset.univ.filter fun i => x ∈ M.act i).card = d) {s : Bool} {k : ℕ} {f : I → X → ℕ} (hf : IsLoad M f)
    (hle : ∀ i x, f i x ≤ k) (hb : ∀ i, Measurable (f i)) (hsrc : ∀ᵐ x ∂μ, side x = s → k ≤ ∑ i, f i x) (htgt : ∀ᵐ x ∂μ, side x = !s → ∑ i, f i x ≤ k) :
    ∀ᵐ x ∂μ, ∑ i, f i x = k := by
  have hbr : ∀ i, Measurable fun x => (f i x : ℝ) := fun i => measurable_from_nat.comp (hb i)
  have hle' : ∀ i x, |(f i x : ℝ)| ≤ k := fun i x => by rw [Nat.abs_cast]; exact_mod_cast hle i x
  have h1 := h.integral_sum hbr hle' (fun i x hx => by rw [hf.off i x hx, Nat.cast_zero]) (fun i x hx => by rw [hf.inv i x hx]) s
  let g : X → ℝ := fun x => ∑ i, (f i x : ℝ)
  have hg : Measurable g := Finset.measurable_fun_sum _ fun i _ => hbr i
  have hgi : Integrable g μ := integrable_of_bdd (D := ∑ _ : I, (k : ℝ)) hg fun x => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hle' i x)
  have hvol : μ.real {x | side x = s} = μ.real {x | side x = !s} := by
    cases s
    · exact h.measure_sides hd hdeg
    · exact (h.measure_sides hd hdeg).symm
  have hsrc' : ∀ᵐ x ∂(μ.restrict {x | side x = s}), 0 ≤ g x - k := by
    refine (ae_restrict_iff' (h.measurableSet_side s)).2 ?_
    filter_upwards [hsrc] with x h2 hx
    have h3 : (k : ℝ) ≤ g x := by change (k : ℝ) ≤ ∑ i, (f i x : ℝ); exact_mod_cast h2 hx
    linarith
  have htgt' : ∀ᵐ x ∂(μ.restrict {x | side x = !s}), 0 ≤ k - g x := by
    refine (ae_restrict_iff' (h.measurableSet_side _)).2 ?_
    filter_upwards [htgt] with x h2 hx
    have h3 : g x ≤ k := by change ∑ i, (f i x : ℝ) ≤ k; exact_mod_cast h2 hx
    linarith
  have h2 : ∫ x in {x | side x = s}, (g x - k) ∂μ = ∫ x in {x | side x = !s}, (g x - k) ∂μ := by
    rw [integral_sub hgi.integrableOn (integrable_const _), integral_sub hgi.integrableOn (integrable_const _), setIntegral_const, setIntegral_const, hvol]
    exact congrArg (· - _) h1
  have h3 : 0 ≤ ∫ x in {x | side x = s}, (g x - k) ∂μ := integral_nonneg_of_ae hsrc'
  have h4 : 0 ≤ ∫ x in {x | side x = !s}, (k - g x) ∂μ := integral_nonneg_of_ae htgt'
  have h5 : ∫ x in {x | side x = !s}, (k - g x) ∂μ = -∫ x in {x | side x = !s}, (g x - k) ∂μ := by
    rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun x => (neg_sub _ _).symm)
  have h6 : ∫ x in {x | side x = s}, (g x - k) ∂μ = 0 := by linarith
  have h7 : ∫ x in {x | side x = !s}, (k - g x) ∂μ = 0 := by linarith
  have hi1 : IntegrableOn (fun x => g x - k) {x | side x = s} μ := (hgi.sub (integrable_const _)).integrableOn
  have hi2 : IntegrableOn (fun x => k - g x) {x | side x = !s} μ := ((integrable_const _).sub hgi).integrableOn
  rw [setIntegral_eq_zero_iff_of_nonneg_ae hsrc' hi1] at h6
  rw [setIntegral_eq_zero_iff_of_nonneg_ae htgt' hi2] at h7
  have h8 := (ae_restrict_iff' (h.measurableSet_side s)).1 h6
  have h9 := (ae_restrict_iff' (h.measurableSet_side _)).1 h7
  filter_upwards [h8, h9] with x hx hx'
  have h10 : g x = k := by
    by_cases hs : side x = s
    · exact sub_eq_zero.1 (hx hs)
    · exact (sub_eq_zero.1 (hx' (Bool.eq_not_of_ne hs))).symm
  have h11 : ((∑ i, f i x : ℕ) : ℝ) = k := by rw [← h10]; push_cast; rfl
  exact_mod_cast h11

open Classical in
/-- **A Borel load that covers one side has the sum `k` almost everywhere** (Section 2.2). -/
theorem ae_total {d : ℕ} (hd : 0 < d) (hdeg : ∀ x, (Finset.univ.filter fun i => x ∈ M.act i).card = d) {s : Bool} {k : ℕ} {f : I → X → ℕ} (hf : Covers M side s k f)
    (hb : ∀ i, Measurable (f i)) : ∀ᵐ x ∂μ, ∑ i, f i x = k :=
  h.ae_total_of_ae hd hdeg hf.toIsLoad (hf.le h.changes) hb (ae_of_all _ hf.source) (ae_of_all _ hf.target)

/-- **Formula (12).** Circulations are orthogonal to the differences of potentials. -/
theorem formula12 {A : I → X → ℝ} (hA : ∀ i, Measurable (A i)) {D : ℝ} (hD : ∀ i x, |A i x| ≤ D) (hoff : ∀ i x, x ∉ M.act i → A i x = 0)
    (hinv : ∀ i, ∀ x ∈ M.act i, A i (M.t i x) = A i x) (hsum : ∀ᵐ x ∂μ, ∑ i, A i x = 0) {P : X → ℝ} (hP : Measurable P) {D' : ℝ} (hP' : ∀ x, |P x| ≤ D') :
    ∑ i, ∫ x in {x | side x = false}, A i x * (P (M.t i x) - P x) ∂μ = 0 := by
  have hPt : ∀ i, Measurable fun x => P (M.t i x) := fun i => hP.comp (h.top.cont i).measurable
  have hbd : ∀ i x y, |A i x * P y| ≤ D * D' := fun i x y => by
    rw [abs_mul]; exact mul_le_mul (hD i x) (hP' y) (abs_nonneg _) ((abs_nonneg _).trans (hD i x))
  have hi1 : ∀ i, Integrable (fun x => A i x * P (M.t i x)) μ := fun i => integrable_of_bdd ((hA i).mul (hPt i)) fun x => hbd i x _
  have hi2 : ∀ i, Integrable (fun x => A i x * P x) μ := fun i => integrable_of_bdd ((hA i).mul hP) fun x => hbd i x _
  have h1 : ∀ i, ∫ x in {x | side x = false}, A i x * (P (M.t i x) - P x) ∂μ =
      ∫ x in {x | side x = true}, A i x * P x ∂μ - ∫ x in {x | side x = false}, A i x * P x ∂μ := fun i => by
    have h2 : ∫ x in {x | side x = false}, A i x * P (M.t i x) ∂μ = ∫ x in {x | side x = true}, A i x * P x ∂μ := by
      rw [h.integral_side i false fun x hx => by rw [hoff i x hx, zero_mul], h.integral_side i true fun x hx => by rw [hoff i x hx, zero_mul],
        show true = !false from rfl, ← h.integral_move i false fun x => A i x * P x]
      exact setIntegral_congr_fun ((h.measurableSet_act i).inter (h.measurableSet_side _)) fun x hx => by
        rw [hinv i x hx.1]
    rw [← h2, ← integral_sub (hi1 i).integrableOn (hi2 i).integrableOn]
    exact integral_congr_ae (ae_of_all _ fun x => mul_sub _ _ _)
  have h2 : ∀ s, ∑ i, ∫ x in {x | side x = s}, A i x * P x ∂μ = 0 := fun s => by
    rw [← integral_finsetSum _ fun i _ => (hi2 i).integrableOn]
    refine integral_eq_zero_of_ae (ae_restrict_of_ae ?_)
    filter_upwards [hsum] with x hx
    rw [← Finset.sum_mul, hx, zero_mul]; rfl
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, h2, h2, sub_zero]

end Preserved

end Paper11
