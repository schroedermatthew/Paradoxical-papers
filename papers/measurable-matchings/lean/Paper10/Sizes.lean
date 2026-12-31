import Paper10.Atomless
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Paper 10: the size of the sets in the equality case (proof of Proposition 10, first step)

`deficit μ G A` is the number `δ(A) = μ(A) - ω(A)`. If (3) holds and (2) fails for every `c < 1`, then the limit `a` of the suprema of
`μ(A)` over all `A` with `δ(A) ≤ ε` is positive.
-/

namespace Paper10

open MeasureTheory Set Function Filter
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} {G : SimpleGraph X} {A : Set X} {φ : X → ℝ} {η : ℝ}

/-- The number `δ(A) = μ(A) - ω(A)`. -/
noncomputable def deficit (μ : Measure X) (G : SimpleGraph X) (A : Set X) : ℝ := μ.real A - (omega μ G A).toReal

/-- The supremum of `μ(A)` over all Borel sets `A` with `δ(A) ≤ ε`. -/
noncomputable def largest (μ : Measure X) (G : SimpleGraph X) (ε : ℝ) : ℝ :=
  sSup {r | ∃ A, MeasurableSet A ∧ deficit μ G A ≤ ε ∧ μ.real A = r}

section

variable [MeasurableEq X] [IsProbabilityMeasure μ]

/-- Condition (3) for the set of all odd components. -/
theorem deficit_ge (hG : R.IsGraph G) (hgap : TutteGap μ G η) (hA : MeasurableSet A) :
    η * μ.real (A ∪ ⋃₀ oddComps G A)ᶜ * μ.real (A ∪ ⋃₀ oddComps G A) ≤ deficit μ G A := by
  have h := hgap A hA (oddComps G A) subset_rfl (isFam_oddComps hG hA).measurableSet_sUnion
  rw [deficit, omega]
  linarith

theorem deficit_nonneg (hG : R.IsGraph G) (hη : 0 ≤ η) (hgap : TutteGap μ G η) (hA : MeasurableSet A) : 0 ≤ deficit μ G A :=
  le_trans (by positivity) (deficit_ge hG hgap hA)

omit [MeasurableEq X] in
theorem le_largest (hA : MeasurableSet A) {ε : ℝ} (h : deficit μ G A ≤ ε) : μ.real A ≤ largest μ G ε :=
  le_csSup ⟨1, by rintro _ ⟨B, -, -, rfl⟩; exact measureReal_le_one⟩ ⟨A, hA, h, rfl⟩

omit [MeasurableEq X] in
theorem deficit_empty_le : deficit μ G ∅ ≤ 0 := by
  rw [deficit, measureReal_empty, zero_sub, neg_nonpos]; exact ENNReal.toReal_nonneg

omit [MeasurableEq X] in
theorem exists_near_largest {ε κ : ℝ} (hε : 0 ≤ ε) (hκ : 0 < κ) :
    ∃ A, MeasurableSet A ∧ deficit μ G A ≤ ε ∧ largest μ G ε - κ < μ.real A := by
  obtain ⟨_, ⟨A, h1, h2, rfl⟩, h3⟩ := exists_lt_of_lt_csSup (s := {r | ∃ A, MeasurableSet A ∧ deficit μ G A ≤ ε ∧ μ.real A = r})
    ⟨_, ∅, MeasurableSet.empty, deficit_empty_le.trans hε, rfl⟩ (show largest μ G ε - κ < largest μ G ε by linarith)
  exact ⟨A, h1, h2, h3⟩

omit [MeasurableEq X] in
theorem largest_mono {ε ε' : ℝ} (hε : 0 ≤ ε) (h : ε ≤ ε') : largest μ G ε ≤ largest μ G ε' :=
  csSup_le_csSup ⟨1, by rintro _ ⟨B, -, -, rfl⟩; exact measureReal_le_one⟩
    ⟨_, ∅, MeasurableSet.empty, deficit_empty_le.trans hε, rfl⟩ fun _ ⟨A, h1, h2, h3⟩ => ⟨A, h1, h2.trans h, h3⟩

/-- **The size of the sets.** There are a number `a > 0` and Borel sets `A i` with `δ(A i) → 0` and `μ(A i) → a`, and all Borel sets
with a small value of `δ` have at most a measure that is not much larger than `a`. -/
theorem exists_size (hG : R.IsGraph G) (hφ : Injective φ) (hφm : Measurable φ) (h0 : ∀ x, μ {x} = 0) (hη : 0 < η)
    (hgap : TutteGap μ G η) (hno : ∀ c < 1, ¬StrictTutte μ G c) :
    ∃ a > 0, (∀ κ > 0, ∃ θ > 0, ∀ B, MeasurableSet B → deficit μ G B ≤ θ → μ.real B ≤ a + κ) ∧
      ∃ A : ℕ → Set X, (∀ i, MeasurableSet (A i)) ∧ Tendsto (fun i => deficit μ G (A i)) atTop (𝓝 0) ∧
        Tendsto (fun i => μ.real (A i)) atTop (𝓝 a) := by
  let L : ℕ → ℝ := fun n => largest μ G (1 / ((n : ℝ) + 1))
  have hpos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hLanti : Antitone L := fun n n' h => largest_mono (hpos n').le (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hL0 : ∀ n, 0 ≤ L n := fun n => measureReal_nonneg.trans (le_largest MeasurableSet.empty (deficit_empty_le.trans (hpos n).le))
  have hbdd : BddBelow (range L) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hL0 n⟩
  set a := ⨅ n, L n with ha
  have hlim : Tendsto L atTop (𝓝 a) := tendsto_atTop_ciInf hLanti hbdd
  have hsmall : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- sets `B n` for which `δ(B n) / μ(B n)` tends to zero
  have hB : ∀ n : ℕ, ∃ B, MeasurableSet B ∧ 0 < μ.real B ∧ deficit μ G B < 1 / ((n : ℝ) + 1) * μ.real B := by
    intro n
    have h1 := hno (1 - 1 / ((n : ℝ) + 1)) (by linarith [hpos n])
    simp only [StrictTutte, not_forall, not_le] at h1
    obtain ⟨B, hB, h2⟩ := h1
    have h3 : 0 < μ.real B := by
      by_contra h4
      have h5 : μ.real B = 0 := le_antisymm (not_lt.1 h4) measureReal_nonneg
      have h6 := deficit_nonneg hG hη.le hgap hB
      rw [deficit, h5] at h6
      rw [h5, mul_zero] at h2
      linarith
    refine ⟨B, hB, h3, ?_⟩
    rw [deficit]
    linarith
  have ha0 : 0 < a := by
    by_contra hcon
    have ha' : a = 0 := le_antisymm (not_lt.1 hcon) (le_ciInf hL0)
    choose B hBm hB0 hBδ using hB
    -- the measures of the sets `B n` tend to zero
    have hδle : ∀ n, deficit μ G (B n) ≤ 1 / ((n : ℝ) + 1) := fun n => by
      have h1 : μ.real (B n) ≤ 1 := measureReal_le_one
      have h2 : 1 / ((n : ℝ) + 1) * μ.real (B n) ≤ 1 / ((n : ℝ) + 1) * 1 := by gcongr
      linarith [hBδ n]
    have h1 : Tendsto (fun n => μ.real (B n)) atTop (𝓝 0) :=
      squeeze_zero (fun n => measureReal_nonneg) (fun n => le_largest (hBm n) (hδle n)) (ha' ▸ hlim)
    -- so do the measures of the sets `R n`
    set r : ℕ → ℝ := fun n => μ.real (B n ∪ ⋃₀ oddComps G (B n))ᶜ with hr
    have hUm : ∀ n, MeasurableSet (⋃₀ oddComps G (B n)) := fun n => (isFam_oddComps hG (hBm n)).measurableSet_sUnion
    have h2 : ∀ n, r n ≤ 1 / ((n : ℝ) + 1) * η⁻¹ := by
      intro n
      have h3 := deficit_ge hG hgap (hBm n)
      have h4 : μ.real (B n) ≤ μ.real (B n ∪ ⋃₀ oddComps G (B n)) := measureReal_mono subset_union_left
      have h5 : 0 ≤ r n := measureReal_nonneg
      have h6 : η * r n * μ.real (B n) ≤ 1 / ((n : ℝ) + 1) * μ.real (B n) :=
        (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (h3.trans (hBδ n).le)
      have h7 := le_of_mul_le_mul_right h6 (hB0 n)
      rw [← div_eq_mul_inv, le_div_iff₀ hη]
      linarith
    have h3 : Tendsto r atTop (𝓝 0) := by
      have h4 := hsmall.mul_const η⁻¹
      rw [zero_mul] at h4
      exact squeeze_zero (fun n => measureReal_nonneg) h2 h4
    -- half of the components
    choose 𝒥 h𝒥 h𝒥m h𝒥h using fun n => (isFam_oddComps hG (hBm n)).exists_half hφ hφm h0
    have h4 : ∀ n, μ.real (⋃₀ 𝒥 n) = (1 - μ.real (B n) - r n) / 2 := by
      intro n
      rw [h𝒥h n]
      have h5 : Disjoint (B n) (⋃₀ oddComps G (B n)) := Set.disjoint_left.2 fun x hx ⟨K, hK, hxK⟩ => (mem_oddComps_iff hK hxK).1 hx
      have h6 := measureReal_union (μ := μ) h5 (hUm n)
      have h7 := probReal_compl_eq_one_sub (μ := μ) ((hBm n).union (hUm n))
      simp only [hr]
      linarith
    set y : ℕ → ℝ := fun n => μ.real (B n) + (1 - μ.real (B n) - r n) / 2 with hy
    have h5 : ∀ n, 0 ≤ μ.real (B n) - η * (1 - y n) * y n := by
      intro n
      have h6 := hgap (B n) (hBm n) (𝒥 n) (h𝒥 n) (h𝒥m n)
      have h7 : Disjoint (B n) (⋃₀ 𝒥 n) := Set.disjoint_left.2 fun x hx ⟨K, hK, hxK⟩ => (mem_oddComps_iff (h𝒥 n hK) hxK).1 hx
      have h8 : μ.real (B n ∪ ⋃₀ 𝒥 n) = y n := by rw [measureReal_union h7 (h𝒥m n), h4 n]
      rw [probReal_compl_eq_one_sub ((hBm n).union (h𝒥m n)), h8] at h6
      exact ENNReal.toReal_nonneg.trans h6
    have h6 : Tendsto y atTop (𝓝 (0 + (1 - 0 - 0) / 2)) := h1.add (((tendsto_const_nhds.sub h1).sub h3).div_const 2)
    have h7 : Tendsto (fun n => μ.real (B n) - η * (1 - y n) * y n) atTop
        (𝓝 (0 - η * (1 - (0 + (1 - 0 - 0) / 2)) * (0 + (1 - 0 - 0) / 2))) :=
      h1.sub (((tendsto_const_nhds.sub h6).const_mul η).mul h6)
    have h8 := ge_of_tendsto' h7 h5
    nlinarith
  refine ⟨a, ha0, fun κ hκ => ?_, ?_⟩
  · obtain ⟨n, hn⟩ := (hlim.eventually_lt_const (show a < a + κ by linarith)).exists
    exact ⟨_, hpos n, fun B hB h => (le_largest hB h).trans hn.le⟩
  · choose A hA1 hA2 hA3 using fun n : ℕ => exists_near_largest (μ := μ) (G := G) (hpos n).le (hpos n)
    refine ⟨A, hA1, squeeze_zero (fun n => deficit_nonneg hG hη.le hgap (hA1 n)) hA2 hsmall, ?_⟩
    have h1 : Tendsto (fun n => L n - 1 / ((n : ℝ) + 1)) atTop (𝓝 (a - 0)) := hlim.sub hsmall
    rw [sub_zero] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 hlim (fun n => (hA3 n).le) fun n => le_largest (hA1 n) (hA2 n)

end

end Paper10
