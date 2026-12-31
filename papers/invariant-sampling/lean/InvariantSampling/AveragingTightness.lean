import InvariantSampling.Averaging

/-!
# Theorem C, §4 condition (1)

The finite initial segment test in Scheme.tight is equivalent to convergence
to zero of the supremum of the expected tails. This is an equivalence for
arbitrary probability rows before assuming any tightness.
-/

open MeasureTheory Filter
open scoped Topology

namespace InvariantSampling

variable {X Ω : Type}

/-- Formula (1) for a family of probability rows a, at a fixed time.
H entries correspond to indices 0 through H-1 in Lean. -/
theorem tightness_iff (E : Setoid X) (a : ℕ → X → ℝ)
    (hnn : ∀ j z, 0 ≤ a j z) (hs : ∀ z, HasSum (fun j => a j z) 1) (x : X) :
    (∀ ε : ℝ, 0 < ε → ∃ H : ℕ, ∀ z, E.r x z →
      1 - ε < ∑ j ∈ Finset.range H, a j z) ↔
    Tendsto (fun H : ℕ => ⨆ z : {z // E.r x z}, ∑' j, a (j + H) z.val)
      atTop (𝓝 0) := by
  let C := {z // E.r x z}
  let tail (H : ℕ) (z : C) := ∑' j, a (j + H) z.val
  let x₀ : C := ⟨x, E.refl x⟩
  let : Nonempty C := ⟨x₀⟩
  have heq (H : ℕ) (z : C) : tail H z = 1 - ∑ j ∈ Finset.range H, a j z.val :=
    ((hasSum_nat_add_iff' H).2 (hs z.val)).tsum_eq
  have hbd (H : ℕ) : BddAbove (Set.range (tail H)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [heq]
    exact sub_le_self _ (Finset.sum_nonneg fun j _ => hnn j z.val)
  change _ ↔ Tendsto (fun H => iSup (tail H)) atTop (𝓝 0)
  constructor
  · intro h
    refine tendsto_order.mpr ⟨fun b hb => .of_forall fun H => ?_, fun ε hε => ?_⟩
    · have hx : 0 ≤ tail H x₀ := tsum_nonneg fun j => hnn (j + H) x
      exact hb.trans_le (hx.trans (le_ciSup (hbd H) x₀))
    · obtain ⟨H, hH⟩ := h (ε / 2) (half_pos hε)
      refine (eventually_ge_atTop H).mono fun K hK =>
        lt_of_le_of_lt (ciSup_le fun z => ?_) (half_lt_self hε)
      rw [heq]
      have hle : (∑ j ∈ Finset.range H, a j z.val) ≤ ∑ j ∈ Finset.range K, a j z.val :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK)
          fun j _ _ => hnn j z.val
      linarith only [hle, hH z.val z.property]
  · intro h ε hε
    obtain ⟨H, hH⟩ := ((tendsto_order.mp h).2 ε hε).exists
    refine ⟨H, fun z hxz => ?_⟩
    have ht := (le_ciSup (hbd H) (⟨z, hxz⟩ : C)).trans_lt hH
    rw [heq] at ht
    change 1 - (∑ j ∈ Finset.range H, a j z) < ε at ht
    linarith only [ht]

/-- §4. Class-invariant probability rows satisfy the uniform tightness test. -/
theorem tightness_of_invariant (E : Setoid X) (a : ℕ → X → ℝ)
    (hs : ∀ z, HasSum (fun j => a j z) 1)
    (hinv : ∀ x y, E.r x y → ∀ j, a j x = a j y) (x : X) (ε : ℝ) (hε : 0 < ε) :
    ∃ H : ℕ, ∀ z, E.r x z → 1 - ε < ∑ j ∈ Finset.range H, a j z := by
  have h := (hs x).tendsto_sum_nat
  obtain ⟨H, hH⟩ := ((tendsto_order.mp h).1 (1 - ε) (sub_lt_self _ hε)).exists
  refine ⟨H, fun z hxz => hH.trans_eq ?_⟩
  exact Finset.sum_congr rfl fun j _ => hinv x z hxz j

variable [MeasurableSpace X] [MeasurableSpace Ω] {E : Setoid X} {μ : Measure Ω}
  [IsProbabilityMeasure μ]

/-- Formula (1) for the actual integrated rows of any admissible scheme. -/
theorem Scheme.expected_tail_tendsto (W : Scheme E μ) (k : ℕ) (x : X) :
    Tendsto (fun H : ℕ => ⨆ z : {z // E.r x z}, ∑' j, ∫ ω, W.w k (j + H) ω z.val ∂μ)
      atTop (𝓝 0) :=
  (tightness_iff E (fun j z => ∫ ω, W.w k j ω z ∂μ)
    (fun j z => integral_nonneg fun ω => W.nonneg k j ω z) (W.meanWeightsSeries k) x).mp
    (W.tight k x)

end InvariantSampling
