import Paper10.Markers
import Paper10.Parity
import Mathlib.Order.Bounds.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Paper 10: powers of an aperiodic map (Proposition 3)

`powerGraph_strictTutte` is condition (2) with the constant `1 / r`, `le_of_strictTutte` says that no smaller constant is possible, and
`proposition3` is the printed statement. The matching part is `no_matching` in the file on the parity argument.
-/

namespace Paper10

open MeasureTheory Set Function Filter
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} {G : SimpleGraph X} {T : X ≃ᵐ X} {r : ℕ}

/-- Points outside `A` whose neighbors all belong to `A` are singleton components of `G - A`. -/
theorem measure_le_omega [MeasurableEq X] (hG : R.IsGraph G) {A I : Set X} (hA : MeasurableSet A) (hI : MeasurableSet I)
    (h1 : ∀ x ∈ I, x ∉ A) (h2 : ∀ x ∈ I, ∀ y, G.Adj x y → y ∈ A) : μ I ≤ omega μ G A := by
  have h3 : ∀ x ∈ I, comp G A x = {x} := fun x hx => by
    refine Subset.antisymm (comp_subset_of_closed (mem_singleton x) ?_) (singleton_subset_iff.2 mem_comp_self)
    rintro y rfl z e hz
    exact absurd (h2 y hx z e) hz
  have h4 : ∀ x ∈ I, {x} ∈ oddComps G A := fun x hx =>
    ⟨x, h1 x hx, (h3 x hx).symm, finite_singleton x, by rw [ncard_singleton]; exact odd_one⟩
  refine (measure_mono fun x hx => ?_).trans ((isFam_oddComps hG hA).le_count hI ?_)
  · exact ⟨⟨{x}, h4 x hx, mem_singleton x⟩, hx⟩
  · intro K hK x hx y hy hxI _
    rw [(mem_oddComps_iff hK hx).2, h3 x hxI] at hy
    exact hy.symm

/-- **Condition (2) with the constant `1 / r`.** The largest point `y` of a finite component of `G - A` sends the mass one to each of
the points `T y, …, T ^ r y` of `A`, and no point receives more than one. -/
theorem powerGraph_strictTutte [MeasurableEq X] [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) (h : Aperiodic T) (hr : 0 < r) :
    StrictTutte μ (powerGraph T r) (1 / r) := by
  intro A hA
  have hG := (powerGraph_isGivenBy (r := r) hT h hr).isGraph (powerGraph_finite h)
  set R := (powerGraph_isGivenBy (r := r) hT h hr).toRel
  set G := powerGraph T r with hGdef
  have hR : ∀ x (k : ℤ), R.r x (power T k x) := fun x k => (powerGraph_reachable h hr).2 ⟨k, rfl⟩
  have hfam := isFam_oddComps hG hA
  -- the largest points of the components
  let P : Set X := {x | x ∈ ⋃₀ oddComps G A ∧ ∀ k : ℕ, 0 < k → power T k x ∉ comp G A x}
  have hP : MeasurableSet P := by
    refine (hfam.measurableSet_sUnion.mem.and (Measurable.forall fun k => measurable_const.imp ?_)).setOf
    exact ((measurable_comp hG hA).comp (measurable_id.prodMk (power T k).measurable)).not
  have h1 : omega μ G A ≤ μ P := by
    refine (hfam.count_le hP fun K hK => ?_).trans (measure_mono inter_subset_right)
    obtain ⟨x, hxA, rfl, hfin, -⟩ := id hK
    have h2 : {k : ℕ | power T k x ∈ comp G A x}.Finite :=
      hfin.preimage fun a _ b _ hab => by exact_mod_cast h.inj hab
    obtain ⟨k, hk, hmax⟩ := h2.exists_maximal ⟨0, mem_comp_self⟩
    refine ⟨power T k x, hk, ⟨_, hK, hk⟩, fun j hj hj' => ?_⟩
    rw [comp_eq_of_mem hk, ← power_add] at hj'
    have h3 : power T ((j + k : ℕ) : ℤ) x ∈ comp G A x := by push_cast; exact hj'
    have := hmax h3 (Nat.le_add_left k j)
    omega
  -- the points after the largest point of a component belong to `A`
  have hadj : ∀ x (k : ℕ), 0 < k → k ≤ r → G.Adj x (power T k x) := fun x k h0 hk =>
    (powerGraph_adj h).2 ⟨k, by omega, by rw [abs_of_nonneg (by omega)]; exact_mod_cast hk, rfl⟩
  have hnA : ∀ x ∈ P, x ∉ A := fun x hx => by
    obtain ⟨K, hK, hxK⟩ := hx.1
    exact (mem_oddComps_iff hK hxK).1
  have h2 : ∀ x ∈ P, ∀ k : ℕ, 0 < k → k ≤ r → power T k x ∈ A := fun x hx k h0 hk =>
    (adj_comp (hnA x hx) mem_comp_self (hadj x k h0 hk)).resolve_right (hx.2 k h0)
  have h3 : (r : ℝ≥0∞) * μ P ≤ 1 * μ A := by
    refine R.mul_measure_le (S := fun x y => ∃ k : ℕ, (0 < k ∧ k ≤ r) ∧ power T k x = y) ?_ ?_ hP hA ?_ ?_
    · exact Measurable.exists fun k => measurable_const.and (((power T k).measurable.comp measurable_fst).eq measurable_snd)
    · rintro x y ⟨k, -, rfl⟩; exact hR x _
    · intro x hx
      have h4 : (fun k : ℕ => power T k x) '' (Finset.Icc 1 r : Finset ℕ) ⊆
          {y | (∃ k : ℕ, (0 < k ∧ k ≤ r) ∧ power T k x = y) ∧ y ∈ A} := by
        rintro _ ⟨k, hk, rfl⟩
        rw [Finset.mem_coe, Finset.mem_Icc] at hk
        exact ⟨⟨k, hk, rfl⟩, h2 x hx k hk.1 hk.2⟩
      have h5 := encard_le_encard h4
      rw [Injective.encard_image (fun a b hab => by exact_mod_cast h.inj hab), encard_coe_eq_coe_finsetCard, Nat.card_Icc,
        Nat.add_sub_cancel] at h5
      exact_mod_cast ENat.toENNReal_le.2 h5
    · intro y hy
      have h4 : {x | (∃ k : ℕ, (0 < k ∧ k ≤ r) ∧ power T k x = y) ∧ x ∈ P}.encard ≤ 1 := by
        rw [encard_le_one_iff]
        have h5 : ∀ x x' : X, ∀ i j : ℕ, i < j → j ≤ r → power T i x' = power T j x → x ∈ P → x' ∈ P → False := by
          intro x x' i j hij hj e hx hx'
          have h6 : power T ((j - i : ℕ) : ℤ) x = x' := by
            rw [show ((j - i : ℕ) : ℤ) = -i + j by omega, power_add, ← e, power_neg_power]
          exact hnA x' hx' (h6 ▸ h2 x hx (j - i) (by omega) (by omega))
        rintro x x' ⟨⟨j, hj, h6⟩, hx⟩ ⟨⟨i, hi, h7⟩, hx'⟩
        rcases lt_trichotomy i j with h8 | rfl | h8
        · exact (h5 x x' i j h8 hj.2 (h7.trans h6.symm) hx hx').elim
        · exact (power T i).injective (h6.trans h7.symm)
        · exact (h5 x' x j i h8 hi.2 (h6.trans h7.symm) hx' hx).elim
      exact_mod_cast ENat.toENNReal_le.2 h4
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  rw [one_mul] at h3
  have h4 : (r : ℝ) * μ.real P ≤ μ.real A := by
    have := ENNReal.toReal_mono (measure_ne_top μ A) h3
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
  have h5 : (omega μ G A).toReal ≤ μ.real P := ENNReal.toReal_mono (measure_ne_top μ P) h1
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hr', mul_comm]
  exact (mul_le_mul_of_nonneg_left h5 hr'.le).trans h4

/-- **Sharpness.** Condition (2) does not hold with a constant that is smaller than `1 / r`. -/
theorem le_of_strictTutte [StandardBorelSpace X] [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) (h : Aperiodic T) (hr : 0 < r)
    {c : ℝ} (hc : StrictTutte μ (powerGraph T r) c) : 1 / (r : ℝ) ≤ c := by
  have hG := (powerGraph_isGivenBy (r := r) hT h hr).isGraph (powerGraph_finite h)
  -- the sets `I_N`
  have h1 : ∀ n : ℕ, ∃ a : ℝ, 1 / ((r : ℝ) + 1) - 1 / ((n + 2 : ℕ) : ℝ) ≤ a ∧ a ≤ 1 / ((r : ℝ) + 1) ∧ a ≤ c * (1 - a) := fun n => by
    obtain ⟨S, hS⟩ := exists_marker (N := n + 2) hT h (by omega)
    obtain ⟨h2, h3⟩ := hS.measure_keep hT (by omega) r
    refine ⟨_, h2, h3, ?_⟩
    have h4 := hS.measurableSet_keep r
    have h5 := hc _ h4.compl
    have h6 : μ (hS.keep r) ≤ omega μ (powerGraph T r) (hS.keep r)ᶜ := by
      refine measure_le_omega hG h4.compl h4 (fun x hx => not_not.2 hx) fun x hx y e hy => ?_
      obtain ⟨k, h7, h8, rfl⟩ := (powerGraph_adj h).1 e
      rw [abs_le] at h8
      rcases lt_or_gt_of_ne h7 with h9 | h9
      · refine hS.keep_far hy (k := (-k).toNat) (by omega) (by omega) ?_
        rwa [Int.toNat_of_nonneg (by omega), power_neg_power]
      · refine hS.keep_far hx (k := k.toNat) (by omega) (by omega) ?_
        rwa [Int.toNat_of_nonneg (by omega)]
    have h7 := ENNReal.toReal_mono (omega_ne_top hG h4.compl) h6
    have h8 : μ.real (hS.keep r)ᶜ = 1 - μ.real (hS.keep r) := probReal_compl_eq_one_sub h4
    rw [h8] at h5
    exact h7.trans h5
  choose a ha1 ha2 ha3 using h1
  have h2 : Tendsto a atTop (𝓝 (1 / ((r : ℝ) + 1))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds ha1 ha2
    have h3 : Tendsto (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 2)
    simpa using (tendsto_const_nhds (x := 1 / ((r : ℝ) + 1))).sub h3
  have h3 : 1 / ((r : ℝ) + 1) ≤ c * (1 - 1 / ((r : ℝ) + 1)) :=
    le_of_tendsto_of_tendsto' h2 ((h2.const_sub 1).const_mul c) ha3
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h4 : 1 - 1 / ((r : ℝ) + 1) = r / (r + 1) := by field_simp; ring
  rw [h4, ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)] at h3
  rwa [div_le_iff₀ hr']

/-- **Proposition 3 (powers of an aperiodic map).** Let `T` be an invertible measure-preserving Borel transformation without periodic
points. For `r ≥ 2` join `x` to `T ^ j x` for `1 ≤ j ≤ r`. The least constant in (2) is `1 / r`. If `T ^ 2` is ergodic, no Borel
matching covers almost every vertex. -/
theorem proposition3 [StandardBorelSpace X] [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) (h : Aperiodic T) (hr : 2 ≤ r) :
    IsLeast {c : ℝ | StrictTutte μ (powerGraph T r) c} (1 / r) ∧
      (Ergodic (T ∘ T) μ → ¬∃ m : X → X, IsMatching (powerGraph T r) m ∧ Measurable m ∧ ∀ᵐ x ∂μ, m x ≠ x) :=
  ⟨⟨powerGraph_strictTutte hT h (by omega), fun _ hc => le_of_strictTutte hT h (by omega) hc⟩,
    fun herg ⟨_, hm, hmm, hcov⟩ => no_matching hT h (by omega) herg hm hmm hcov⟩

end Paper10
