import Paper10.Coloring
import Paper10.Powers
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Measure.Real

/-!
# Paper 10: markers and blocks (sharpness in Proposition 3)

A Borel maximal independent set for the distances `1, …, N - 1` gives markers whose consecutive distances lie between `N` and `2 N - 1`.
Every point `x` lies in the half-open block that begins at the last marker before it. Its position in the block is `back`, and
`back + fwd` is the length of the block. All levels over the markers of the blocks of one length have the same measure (`measure_blocks`).
Keeping the positions `j (r + 1)` with `j < ⌊h / (r + 1)⌋` gives an independent set `keep` whose measure is almost `1 / (r + 1)`.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X} {S : Set X} {N r : ℕ} {x : X}

/-- A Borel set `S` of markers: different points of `S` in one orbit are at least `N` steps apart, and every point is within `N - 1`
steps of a point of `S`. -/
structure IsMarker (T : X ≃ᵐ X) (N : ℕ) (S : Set X) : Prop where
  measurable : MeasurableSet S
  far : ∀ x ∈ S, ∀ k : ℤ, power T k x ∈ S → k ≠ 0 → (N : ℤ) ≤ |k|
  near : ∀ x, ∃ k : ℤ, |k| < N ∧ power T k x ∈ S

theorem exists_marker [StandardBorelSpace X] (hT : MeasurePreserving T μ μ) (h : Aperiodic T) (hN : 1 < N) : ∃ S, IsMarker T N S := by
  obtain ⟨φ, hφ⟩ := exists_measurableEmbedding_real X
  have hG := (powerGraph_isGivenBy (r := N - 1) hT h (by omega)).isGraph (powerGraph_finite h)
  obtain ⟨S, hS, h1, h2⟩ := exists_maximal_independent hG hφ.injective hφ.measurable
  refine ⟨S, hS, fun x hx k hk h0 => ?_, fun x => ?_⟩
  · by_contra! h3
    exact h1 x hx _ hk ((powerGraph_adj h).2 ⟨k, h0, by omega, rfl⟩)
  · by_cases hx : x ∈ S
    · exact ⟨0, by rw [abs_zero]; omega, hx⟩
    · obtain ⟨y, hy, e⟩ := h2 x hx
      obtain ⟨k, -, h3, rfl⟩ := (powerGraph_adj h).1 e
      exact ⟨k, by omega, hy⟩

namespace IsMarker

variable (hS : IsMarker T N S)
include hS

/-- There are markers in both directions. -/
theorem exists_back (x : X) : ∃ b : ℕ, power T (-b) x ∈ S := by
  obtain ⟨k, h1, h2⟩ := hS.near (power T (-N) x)
  rw [← power_add] at h2
  rw [abs_lt] at h1
  exact ⟨(N - k).toNat, by rwa [Int.toNat_of_nonneg (by omega), neg_sub, sub_eq_add_neg]⟩

theorem exists_fwd (x : X) : ∃ f : ℕ, 0 < f ∧ f < 2 * N ∧ power T f x ∈ S := by
  obtain ⟨k, h1, h2⟩ := hS.near (power T N x)
  rw [← power_add] at h2
  rw [abs_lt] at h1
  exact ⟨(k + N).toNat, by omega, by omega, by rwa [Int.toNat_of_nonneg (by omega)]⟩

open Classical in
/-- The position of `x` in its block. -/
noncomputable def back (x : X) : ℕ := Nat.find (hS.exists_back x)

open Classical in
/-- The number of steps from `x` to the next marker after `x`. -/
noncomputable def fwd (x : X) : ℕ := Nat.find (hS.exists_fwd x)

theorem back_mem (x : X) : power T (-hS.back x) x ∈ S := by classical exact Nat.find_spec (hS.exists_back x)

theorem fwd_mem (x : X) : 0 < hS.fwd x ∧ hS.fwd x < 2 * N ∧ power T (hS.fwd x) x ∈ S := by
  classical exact Nat.find_spec (hS.exists_fwd x)

theorem back_eq_iff {b : ℕ} : hS.back x = b ↔ power T (-b) x ∈ S ∧ ∀ c < b, power T (-c) x ∉ S := by
  classical rw [back, Nat.find_eq_iff]

theorem fwd_eq_iff {f : ℕ} : hS.fwd x = f ↔ (0 < f ∧ power T f x ∈ S) ∧ ∀ g < f, 0 < g → power T g x ∉ S := by
  classical
  constructor
  · rintro rfl
    exact ⟨⟨(hS.fwd_mem x).1, (hS.fwd_mem x).2.2⟩, fun g hg h0 h => Nat.find_min (hS.exists_fwd x) hg
      ⟨h0, hg.trans (hS.fwd_mem x).2.1, h⟩⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rcases lt_trichotomy (hS.fwd x) f with h | h | h
    · exact absurd (hS.fwd_mem x).2.2 (h3 _ h (hS.fwd_mem x).1)
    · exact h
    · exact absurd ⟨h1, h.trans (hS.fwd_mem x).2.1, h2⟩ (Nat.find_min (hS.exists_fwd x) h)

theorem measurable_back : Measurable hS.back := by
  classical exact measurable_find _ fun b => (power T (-b)).measurable hS.measurable

theorem measurable_fwd : Measurable hS.fwd := by
  classical
  refine measurable_find _ fun f => ?_
  exact ((measurable_const (a := 0 < f)).and ((measurable_const (a := f < 2 * N)).and
    (hS.measurable.mem.comp (power T f).measurable))).setOf

/-- The next marker after a marker is between `N` and `2 N - 1` steps away. -/
theorem le_fwd (hx : x ∈ S) : N ≤ hS.fwd x := by
  obtain ⟨h1, -, h2⟩ := hS.fwd_mem x
  have := hS.far x hx _ h2 (by omega)
  rw [abs_of_nonneg (by omega)] at this
  exact_mod_cast this

/-- The level `i` over the markers of the blocks of length `i + f`. -/
theorem level (i f : ℕ) (hf : 0 < f) :
    hS.back x = i ∧ hS.fwd x = f ↔ power T (-i) x ∈ S ∧ hS.fwd (power T (-i) x) = i + f := by
  rw [back_eq_iff, fwd_eq_iff, fwd_eq_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨-, h3⟩, h4⟩
    refine ⟨h1, ⟨by omega, ?_⟩, fun g hg h0 => ?_⟩
    · rw [← power_add]; push_cast; rwa [add_neg_cancel_comm]
    · rw [← power_add]
      rcases le_or_gt g i with h | h
      · have := h2 (i - g) (by omega)
        rwa [show (g : ℤ) + -i = -((i - g : ℕ) : ℤ) by omega]
      · have := h4 (g - i) (by omega) (by omega)
        rwa [show (g : ℤ) + -i = ((g - i : ℕ) : ℤ) by omega]
  · rintro ⟨h1, ⟨-, h3⟩, h4⟩
    refine ⟨⟨h1, fun c hc => ?_⟩, ⟨hf, ?_⟩, fun g hg h0 => ?_⟩
    · have := h4 (i - c) (by omega) (by omega)
      rwa [← power_add, show ((i - c : ℕ) : ℤ) + -i = -c by omega] at this
    · rw [← power_add] at h3; push_cast at h3; rwa [add_neg_cancel_comm] at h3
    · have := h4 (i + g) (by omega) (by omega)
      rwa [← power_add, show ((i + g : ℕ) : ℤ) + -i = g by omega] at this

/-- The markers of the blocks of length `h`. -/
def start (h : ℕ) : Set X := {x | x ∈ S ∧ hS.fwd x = h}

theorem measurableSet_start (h : ℕ) : MeasurableSet (hS.start h) :=
  (hS.measurable.mem.and (hS.measurable_fwd.eq_const h)).setOf

/-- For each block length all levels have the same measure. Adding them gives the measure of a set that is described by the position in
the block and the length of the block. -/
theorem measure_blocks [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) (Q : ℕ → ℕ → Prop) [∀ i h, Decidable (Q i h)] :
    μ.real {x | Q (hS.back x) (hS.back x + hS.fwd x)} =
      ∑ h ∈ Finset.range (2 * N), (((Finset.range h).filter fun i => Q i h).card : ℝ) * μ.real (hS.start h) := by
  classical
  let g : X → ℕ × ℕ := fun x => (hS.back x, hS.back x + hS.fwd x)
  have hg : Measurable g := hS.measurable_back.prodMk (hS.measurable_back.add hS.measurable_fwd)
  let s : Finset (Σ _ : ℕ, ℕ) := (Finset.range (2 * N)).sigma fun h => (Finset.range h).filter fun i => Q i h
  let t : Finset (ℕ × ℕ) := s.image fun q => (q.2, q.1)
  have h1 : {x | Q (hS.back x) (hS.back x + hS.fwd x)} = g ⁻¹' t := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, Finset.mem_coe, t, s, Finset.mem_image, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
      Sigma.exists, g, Prod.mk.injEq]
    constructor
    · intro h
      refine ⟨_, _, ⟨?_, Nat.lt_add_of_pos_right (hS.fwd_mem x).1, h⟩, rfl, rfl⟩
      obtain ⟨h2, h3⟩ := (hS.level _ _ (hS.fwd_mem x).1).1 ⟨rfl, rfl⟩
      rw [← h3]; exact (hS.fwd_mem _).2.1
    · rintro ⟨h, i, ⟨-, -, h2⟩, rfl, rfl⟩
      exact h2
  have h2 : ∀ q ∈ s, μ.real (g ⁻¹' {(q.2, q.1)}) = μ.real (hS.start q.1) := by
    rintro ⟨h, i⟩ hq
    simp only [s, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hq
    have h3 : g ⁻¹' {(i, h)} = power T (-i) ⁻¹' hS.start h := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, g, Prod.mk.injEq, start, mem_ofPred_eq]
      have h4 := hS.level (x := x) i (h - i) (by omega)
      rw [show i + (h - i) = h by omega] at h4
      rw [← h4]
      exact ⟨fun h5 => ⟨h5.1, by omega⟩, fun h5 => ⟨h5.1, by omega⟩⟩
    rw [h3]
    exact (measurePreserving_power hT (-i)).measureReal_preimage (hS.measurableSet_start h).nullMeasurableSet
  rw [h1, ← sum_measureReal_preimage_singleton t fun y _ => hg (measurableSet_singleton y),
    Finset.sum_image fun a _ b _ hab => by
      obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
      simp only [Prod.mk.injEq] at hab; obtain ⟨rfl, rfl⟩ := hab; rfl, Finset.sum_congr rfl h2, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun h _ => ?_
  dsimp only
  rw [Finset.sum_const, nsmul_eq_mul]

/-- The set `I_N`: in a block of length `h` it contains the positions `j (r + 1)` with `0 ≤ j < ⌊h / (r + 1)⌋`. -/
def keep (r : ℕ) : Set X := {x | ∃ j < (hS.back x + hS.fwd x) / (r + 1), hS.back x = j * (r + 1)}

theorem measurableSet_keep (r : ℕ) : MeasurableSet (hS.keep r) := by
  have h : hS.keep r = (fun x => (hS.back x, hS.fwd x)) ⁻¹' {q | ∃ j < (q.1 + q.2) / (r + 1), q.1 = j * (r + 1)} := rfl
  rw [h]
  exact (hS.measurable_back.prodMk hS.measurable_fwd) (Set.to_countable _).measurableSet

/-- The last retained point of a block is at least `r + 1` steps before the next block. -/
theorem lt_fwd (hx : x ∈ hS.keep r) : r + 1 ≤ hS.fwd x := by
  obtain ⟨j, h1, h2⟩ := hx
  have h3 : (j + 1) * (r + 1) ≤ hS.back x + hS.fwd x := (Nat.le_div_iff_mul_le (Nat.succ_pos r)).1 h1
  rw [add_mul, one_mul] at h3
  omega

/-- Two different points of `I_N` in one orbit are more than `r` steps apart. -/
theorem keep_far (hx : x ∈ hS.keep r) {k : ℕ} (hk : 0 < k) (hkr : k ≤ r) : power T k x ∉ hS.keep r := by
  intro hy
  have h1 := hS.lt_fwd hx
  have h2 : hS.back (power T k x) = hS.back x + k ∧ hS.fwd (power T k x) = hS.fwd x - k := by
    rw [hS.level _ _ (by omega), ← power_add, show (-((hS.back x + k : ℕ) : ℤ) + k : ℤ) = -hS.back x by push_cast; ring]
    have h3 := (hS.level (x := x) _ _ (hS.fwd_mem x).1).1 ⟨rfl, rfl⟩
    exact ⟨h3.1, by rw [h3.2]; omega⟩
  obtain ⟨i, -, h3⟩ := hx
  obtain ⟨j, -, h4⟩ := hy
  rw [h2.1, h3] at h4
  have h5 : (r + 1) ∣ k := (Nat.dvd_add_right (Dvd.intro_left i rfl)).1 ⟨j, by rw [h4, mul_comm]⟩
  exact absurd (Nat.le_of_dvd hk h5) (by omega)

/-- **The measure of `I_N`** lies between `1 / (r + 1) - 1 / N` and `1 / (r + 1)`. -/
theorem measure_keep [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) (hN : 0 < N) (r : ℕ) :
    1 / ((r : ℝ) + 1) - 1 / N ≤ μ.real (hS.keep r) ∧ μ.real (hS.keep r) ≤ 1 / ((r : ℝ) + 1) := by
  classical
  have h1 := hS.measure_blocks hT fun i h => ∃ j < h / (r + 1), i = j * (r + 1)
  have h2 := hS.measure_blocks hT fun _ _ => True
  rw [show {x | True} = (univ : Set X) from rfl, probReal_univ] at h2
  -- a block of length `h` contains `⌊h / (r + 1)⌋` points of `I_N`
  have h3 : ∀ h, ((Finset.range h).filter fun i => ∃ j < h / (r + 1), i = j * (r + 1)).card = h / (r + 1) := fun h => by
    have h4 : ((Finset.range h).filter fun i => ∃ j < h / (r + 1), i = j * (r + 1)) = (Finset.range (h / (r + 1))).image (· * (r + 1)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨-, j, h5, rfl⟩; exact ⟨j, h5, rfl⟩
      · rintro ⟨j, h5, rfl⟩
        exact ⟨((Nat.lt_div_iff_mul_lt (Nat.succ_pos r)).1 h5).trans_le (Nat.sub_le _ _), j, h5, rfl⟩
    rw [h4, Finset.card_image_of_injective _ fun a b hab => Nat.eq_of_mul_eq_mul_right (Nat.succ_pos r) hab, Finset.card_range]
  simp only [h3] at h1
  simp only [Finset.filter_true, Finset.card_range] at h2
  have hr : (0 : ℝ) < r + 1 := by positivity
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  change μ.real (hS.keep r) = _ at h1
  have h4 : ∀ c : ℝ, c = ∑ h ∈ Finset.range (2 * N), (h * c) * μ.real (hS.start h) := fun c => by
    calc c = c * 1 := (mul_one c).symm
      _ = c * ∑ h ∈ Finset.range (2 * N), (h : ℝ) * μ.real (hS.start h) := by rw [← h2]
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun h _ => by ring
  rw [h1]
  constructor
  · rw [h4 (1 / ((r : ℝ) + 1) - 1 / N)]
    refine Finset.sum_le_sum fun h _ => ?_
    -- there are no blocks of length less than `N`
    by_cases h5 : N ≤ h
    · refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
      have h6 : (h : ℝ) / (r + 1) ≤ (h / (r + 1) : ℕ) + 1 := by
        rw [div_le_iff₀ hr]
        have h7 : h ≤ (h / (r + 1) + 1) * (r + 1) := by
          have h8 := Nat.div_add_mod h (r + 1)
          have h9 := Nat.mod_lt h (show 0 < r + 1 by omega)
          rw [add_mul, one_mul, mul_comm]; omega
        exact_mod_cast h7
      have h7 : (1 : ℝ) ≤ h / N := (one_le_div hN').2 (by exact_mod_cast h5)
      calc (h : ℝ) * (1 / (r + 1) - 1 / N) = h / (r + 1) - h / N := by ring
        _ ≤ (h / (r + 1) : ℕ) := by linarith
    · have h6 : hS.start h = ∅ := eq_empty_of_forall_notMem fun x hx => h5 (hx.2 ▸ hS.le_fwd hx.1)
      rw [h6, measureReal_empty, mul_zero, mul_zero]
  · rw [h4 (1 / ((r : ℝ) + 1))]
    refine Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
    have h5 := Nat.cast_div_le (α := ℝ) (m := h) (n := r + 1)
    push_cast at h5
    rw [mul_one_div]
    exact_mod_cast h5

end IsMarker

end Paper10
