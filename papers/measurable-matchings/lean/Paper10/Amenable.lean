import Paper10.Cayley
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Group.FoelnerFilter
import Mathlib.MeasureTheory.Measure.Count

/-!
# Paper 10: amenable groups (Section 9)

A group is amenable if it has a finitely additive probability measure that is defined on all subsets and invariant under left translations. In a
group that is not amenable every finite set has a large boundary (`exists_isoperimetric`). Otherwise there would be a Følner sequence, and a limit
along an ultrafilter gives an invariant measure. For this step we use Mathlib's file on Følner filters.
-/

namespace Paper10

open MeasureTheory Set Function Filter
open scoped ENNReal Pointwise symmDiff Topology

variable {Γ : Type*} [Group Γ]

variable (Γ) in
/-- `Γ` has a finitely additive probability measure on all subsets that is invariant under left translations. -/
def Amenable : Prop := ∃ m : Set Γ → ℝ≥0∞, m univ = 1 ∧ (∀ s t, Disjoint s t → m (s ∪ t) = m s + m t) ∧ ∀ (g : Γ) (s : Set Γ), m (g • s) = m s

/-- A sequence of finite nonempty sets is a Følner sequence if the condition holds for a set of generators. -/
theorem amenable_of_generators {S : Finset Γ} (hS : IsGenerating S) {F : ℕ → Finset Γ} (hne : ∀ n, (F n).Nonempty)
    (h : ∀ s ∈ S, Tendsto (fun n => (((s • (F n : Set Γ)) ∆ (F n : Set Γ)).encard : ℝ≥0∞) / ((F n : Set Γ).encard : ℝ≥0∞)) atTop (𝓝 0)) :
    Amenable Γ := by
  classical
  let _ : MeasurableSpace Γ := ⊤
  have hc : ∀ s : Set Γ, Measure.count s = (s.encard : ℝ≥0∞) := fun s => Measure.count_apply MeasurableSet.of_discrete
  have : SMulInvariantMeasure Γ Γ (Measure.count : Measure Γ) := ⟨fun g s _ => by
    rw [hc, hc, show (fun x => g • x) ⁻¹' s = g⁻¹ • s by rw [Set.preimage_smul], encard_smul_set]⟩
  -- the elements with this property form a subgroup
  have key : ∀ g : Γ, Tendsto (fun n => (((g • (F n : Set Γ)) ∆ (F n : Set Γ)).encard : ℝ≥0∞) / ((F n : Set Γ).encard : ℝ≥0∞)) atTop (𝓝 0) := by
    intro g
    have hg : g ∈ Subgroup.closure (S : Set Γ) := hS.closure ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem s hs => exact h s hs
    | one => simp
    | mul a b _ _ iha ihb =>
      have h0 := iha.add ihb
      rw [add_zero] at h0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le) fun n => ?_
      change _ ≤ _ / ((F n : Set Γ).encard : ℝ≥0∞) + _ / ((F n : Set Γ).encard : ℝ≥0∞)
      rw [← ENNReal.add_div]
      refine ENNReal.div_le_div_right ?_ _
      rw [← ENat.toENNReal_add]
      refine ENat.toENNReal_le.2 ?_
      have h1 : ((a * b) • (F n : Set Γ)) ∆ (F n : Set Γ) ⊆ (a • (F n : Set Γ)) ∆ (F n : Set Γ) ∪ a • ((b • (F n : Set Γ)) ∆ (F n : Set Γ)) := by
        rw [mul_smul, Set.smul_set_symmDiff, union_comm]
        exact _root_.symmDiff_triangle _ _ _
      refine (encard_le_encard h1).trans ((encard_union_le _ _).trans ?_)
      rw [encard_smul_set]
    | inv a _ iha =>
      refine iha.congr fun n => ?_
      have h1 : (a⁻¹ • (F n : Set Γ)) ∆ (F n : Set Γ) = a⁻¹ • ((a • (F n : Set Γ)) ∆ (F n : Set Γ)) := by
        rw [Set.smul_set_symmDiff, inv_smul_smul, symmDiff_comm]
      rw [h1, encard_smul_set]
  have hF : IsFoelner Γ Measure.count atTop fun n => (F n : Set Γ) := by
    refine ⟨Eventually.of_forall fun n => MeasurableSet.of_discrete, Eventually.of_forall fun n => ?_, Eventually.of_forall fun n => ?_, fun g => ?_⟩
    · rw [hc]
      have h1 : (F n : Set Γ).encard ≠ 0 := encard_ne_zero.2 (hne n)
      exact_mod_cast h1
    · rw [hc, encard_coe_eq_coe_finsetCard]; exact ENNReal.natCast_ne_top _
    · simp only [hc]; exact key g
  obtain ⟨m, h1, h2, h3⟩ := hF.amenable
  exact ⟨m, h1, fun s t => h2 s t MeasurableSet.of_discrete, h3⟩

/-- **The isoperimetric inequality.** Let `S` be a finite symmetric set of generators of a group that is not amenable. Then for some `ε > 0` every
finite set `F` has at least `ε |F|` pairs `(s, g)` with `g ∈ F` and `s g ∉ F`. -/
theorem exists_isoperimetric {S : Finset Γ} (hS : IsGenerating S) (hΓ : ¬Amenable Γ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ F : Finset Γ, ε * F.card ≤ ∑ s ∈ S, ({g | g ∈ F ∧ s * g ∉ F}.ncard : ℝ) := by
  classical
  by_contra! h
  refine hΓ ?_
  have h1 : ∀ n : ℕ, ∃ F : Finset Γ, ∑ s ∈ S, ({g | g ∈ F ∧ s * g ∉ F}.ncard : ℝ) < 1 / ((n : ℝ) + 1) * F.card := fun n => h _ (by positivity)
  choose F hF using h1
  have hne : ∀ n, (F n).Nonempty := fun n => by
    by_contra h2
    have h3 := hF n
    rw [Finset.not_nonempty_iff_eq_empty.1 h2, Finset.card_empty, Nat.cast_zero, mul_zero] at h3
    exact absurd h3 (not_lt.2 (Finset.sum_nonneg fun s _ => Nat.cast_nonneg _))
  refine amenable_of_generators hS hne fun s hs => ?_
  -- the symmetric difference has twice as many points as the boundary
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
    have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    rw [mul_zero] at h2
    have h3 := ENNReal.tendsto_ofReal h2
    rwa [ENNReal.ofReal_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) fun n => ?_
  have hfin : ∀ t : Γ, {g | g ∈ F n ∧ t * g ∉ F n}.Finite := fun t => (F n).finite_toSet.subset fun g hg => hg.1
  have h2 : (s • (F n : Set Γ)) ∆ (F n : Set Γ) ⊆ (fun g => s * g) '' {g | g ∈ F n ∧ s * g ∉ F n} ∪ {g | g ∈ F n ∧ s⁻¹ * g ∉ F n} := by
    rintro g (⟨⟨g', hg', rfl⟩, h3⟩ | ⟨h3, h4⟩)
    · exact .inl ⟨g', ⟨hg', h3⟩, rfl⟩
    · exact .inr ⟨h3, fun h5 => h4 ⟨s⁻¹ * g, h5, mul_inv_cancel_left s g⟩⟩
  have h3 : ((s • (F n : Set Γ)) ∆ (F n : Set Γ)).ncard ≤ {g | g ∈ F n ∧ s * g ∉ F n}.ncard + {g | g ∈ F n ∧ s⁻¹ * g ∉ F n}.ncard :=
    (ncard_le_ncard h2 (((hfin s).image _).union (hfin s⁻¹))).trans ((ncard_union_le _ _).trans (add_le_add (ncard_image_le (hfin s)) le_rfl))
  have h4 : ∀ t ∈ S, ({g | g ∈ F n ∧ t * g ∉ F n}.ncard : ℝ) ≤ 1 / ((n : ℝ) + 1) * (F n).card := fun t ht =>
    (Finset.single_le_sum (f := fun t => ({g | g ∈ F n ∧ t * g ∉ F n}.ncard : ℝ)) (fun _ _ => Nat.cast_nonneg _) ht).trans (hF n).le
  have h5 : (((s • (F n : Set Γ)) ∆ (F n : Set Γ)).ncard : ℝ) ≤ 2 * (1 / ((n : ℝ) + 1)) * (F n).card := by
    have h6 : (((s • (F n : Set Γ)) ∆ (F n : Set Γ)).ncard : ℝ) ≤ {g | g ∈ F n ∧ s * g ∉ F n}.ncard + {g | g ∈ F n ∧ s⁻¹ * g ∉ F n}.ncard := by
      exact_mod_cast h3
    linarith [h4 s hs, h4 s⁻¹ (hS.inv_mem s hs)]
  have hD : ((s • (F n : Set Γ)) ∆ (F n : Set Γ)).Finite := (((hfin s).image _).union (hfin s⁻¹)).subset h2
  have hpos : (0 : ℝ) < (F n).card := by exact_mod_cast (hne n).card_pos
  rw [← hD.cast_ncard_eq, encard_coe_eq_coe_finsetCard]
  change (((s • (F n : Set Γ)) ∆ (F n : Set Γ)).ncard : ℝ≥0∞) / ((F n).card : ℝ≥0∞) ≤ _
  rw [ENNReal.div_le_iff (by exact_mod_cast (hne n).card_pos.ne') (ENNReal.natCast_ne_top _), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h5

end Paper10
