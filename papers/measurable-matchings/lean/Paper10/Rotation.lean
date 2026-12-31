import Paper10.PropThree
import Paper10.TheoremAa
import Mathlib.Dynamics.Ergodic.Action.OfMinimal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Paper 10: irrational rotations (the example after Proposition 3)

For the rotation of the circle by an irrational number the graph of the powers `T, …, T ^ r` satisfies (2) with the constant `1 / r`,
all degrees are `2 r`, and no measurable matching covers almost every vertex. So Theorem A(a) shows that the graph fails (1). This is the
example that Sections 1.1 and 1.2 refer to: condition (2) alone does not suffice, however small its constant is. The file also contains
the remark in Section 1.2 on independent sets.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

/-- **Independent sets (Section 1.2).** Condition (2) implies `μ(I) ≤ c μ(N(I))` for every Borel independent set `I`. -/
theorem measure_independent_le {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ] {R : MPRel μ}
    {G : SimpleGraph X} (hG : R.IsGraph G) {c : ℝ} (hc : StrictTutte μ G c) {I : Set X} (hI : MeasurableSet I)
    (h : ∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y) : μ.real I ≤ c * μ.real {y | ∃ x ∈ I, G.Adj x y} := by
  have hN : MeasurableSet {y | ∃ x ∈ I, G.Adj x y} := by
    have h1 : {y | ∃ x ∈ I, G.Adj x y} = {y | ∃ x, R.r y x ∧ (x ∈ I ∧ G.Adj x y)} := by
      ext y; exact ⟨fun ⟨x, h2, h3⟩ => ⟨x, hG.rel h3.symm, h2, h3⟩, fun ⟨x, _, h2⟩ => ⟨x, h2⟩⟩
    rw [h1]
    exact (R.measurable_exists measurable_id ((hI.mem.comp measurable_snd).and
      (hG.measurable.comp (measurable_snd.prodMk measurable_fst)))).setOf
  refine le_trans ?_ (hc _ hN)
  exact ENNReal.toReal_mono (omega_ne_top hG hN)
    (measure_le_omega hG hN hI (fun x hx ⟨y, hy, e⟩ => h y hy x hx e) fun x hx y e => ⟨x, hx, e⟩)

instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

/-- The rotation of the circle `ℝ / ℤ` by `α`. -/
noncomputable def rotation (α : ℝ) : UnitAddCircle ≃ᵐ UnitAddCircle := MeasurableEquiv.addLeft (α : UnitAddCircle)

variable {α : ℝ}

theorem rotation_apply (x : UnitAddCircle) : rotation α x = α + x := rfl

theorem iterate_rotation (n : ℕ) (x : UnitAddCircle) : (rotation α)^[n] x = n • (α : UnitAddCircle) + x := by
  induction n generalizing x with
  | zero => rw [iterate_zero_apply, zero_nsmul, zero_add]
  | succ n ih => rw [iterate_succ_apply, ih, rotation_apply, succ_nsmul, add_assoc]

theorem measurePreserving_rotation (α : ℝ) : MeasurePreserving (rotation α) volume volume :=
  measurePreserving_add_left volume (α : UnitAddCircle)

/-- An irrational rotation has no periodic points. -/
theorem aperiodic_rotation (hα : Irrational α) : Aperiodic (rotation α) := by
  intro x n hn h
  rw [iterate_rotation, add_eq_right] at h
  have h1 : addOrderOf (α : UnitAddCircle) = 0 := by
    rw [← AddCircle.denseRange_zsmul_iff, AddCircle.denseRange_zsmul_coe_iff, div_one]; exact hα
  have h2 := addOrderOf_dvd_of_nsmul_eq_zero h
  rw [h1, zero_dvd_iff] at h2
  omega

/-- The square of an irrational rotation is ergodic. -/
theorem ergodic_rotation_sq (hα : Irrational α) : Ergodic (rotation α ∘ rotation α) (volume : Measure UnitAddCircle) := by
  have h1 : (rotation α ∘ rotation α : UnitAddCircle → UnitAddCircle) = fun x => ((α + α : ℝ) : UnitAddCircle) + x := by
    funext x; rw [comp_apply, rotation_apply, rotation_apply, AddCircle.coe_add, add_assoc]
  rw [h1]
  refine ergodic_add_left_of_denseRange_zsmul ?_ volume
  rw [AddCircle.denseRange_zsmul_coe_iff, div_one, ← two_mul]
  exact_mod_cast hα.ratCast_mul (q := 2) two_ne_zero

/-- **Irrational rotations.** The graph of the powers `T, …, T ^ r` of an irrational rotation `T` has the degree `2 r` and satisfies (2)
with the constant `1 / r`, but it has no Borel matching that covers almost every vertex. By Theorem A(a) it fails edge expansion (1) for
every constant `c₀ > 0`. -/
theorem rotation_example (hα : Irrational α) {r : ℕ} (hr : 2 ≤ r) :
    (∀ x, deg (powerGraph (rotation α) r) x = 2 * r) ∧ StrictTutte volume (powerGraph (rotation α) r) (1 / r) ∧
      (¬∃ m : UnitAddCircle → UnitAddCircle, IsMatching (powerGraph (rotation α) r) m ∧ Measurable m ∧ ∀ᵐ x, m x ≠ x) ∧
      ∀ c₀ > 0, ¬Expands volume (powerGraph (rotation α) r) c₀ := by
  have hT := measurePreserving_rotation α
  have h := aperiodic_rotation hα
  obtain ⟨h1, h2⟩ := proposition3 hT h hr
  have h3 := h2 (ergodic_rotation_sq hα)
  refine ⟨powerGraph_deg h, h1.1, h3, fun c₀ hc₀ hexp => h3 ?_⟩
  refine theoremA_a (powerGraph_isGivenBy hT h (by omega)) (powerGraph_finite h) hc₀ hexp ?_ ?_ h1.1
  · simp only [powerGraph_deg h, lintegral_const, measure_univ, mul_one]
    exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  · rw [div_lt_one (by positivity)]; exact_mod_cast hr

end Paper10
