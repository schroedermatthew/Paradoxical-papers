import Paper10.Powers
import Paper10.Borel
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Real

/-!
# Paper 10: the parity argument (last part of the proof of Proposition 3)

For a matching of the graph of the powers of `T` let `q x` be the number of its edges that join a point `≤ x` to a point `> x` of the
orbit. If the matching covers `T x`, then `q (T x) = q x ± 1` (`crossing_succ`). So the points with an even number are exchanged with the
other ones, which is impossible if `T ^ 2` is ergodic.
-/

namespace Paper10

open MeasureTheory Set Function Filter
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X} {r : ℕ} {m : X → X} {x : X}

/-- The lower ends of the edges of the matching that join a point `≤ x` to a point `> x` of the orbit of `x`. -/
def Crossing (T : X ≃ᵐ X) (m : X → X) (x : X) : Set X := {y | ∃ i j : ℕ, 0 < j ∧ power T (-i) x = y ∧ m y = power T j x}

/-- The number of these edges is finite. -/
theorem finite_crossing (h : Aperiodic T) (hm : IsMatching (powerGraph T r) m) (x : X) : (Crossing T m x).Finite := by
  refine ((finite_Iic r).image fun i : ℕ => power T (-i) x).subset ?_
  rintro y ⟨i, j, h1, rfl, h2⟩
  have h3 : m (power T (-i) x) ≠ power T (-i) x := fun h4 => by
    have := h.inj (h4.symm.trans h2); omega
  obtain ⟨k, -, h4, h5⟩ := (powerGraph_adj h).1 (hm.2 _ h3)
  rw [h2, ← power_add] at h5
  have h6 := h.inj h5
  refine ⟨i, ?_, rfl⟩
  rw [abs_le] at h4
  rw [mem_Iic]; omega

/-- **The step from `x` to `T x`.** Only the edge at `T x` changes sides. -/
theorem crossing_succ (h : Aperiodic T) (hm : IsMatching (powerGraph T r) m) (hx : m (T x) ≠ T x) :
    (Crossing T m (T x)).ncard = (Crossing T m x).ncard + 1 ∨ (Crossing T m x).ncard = (Crossing T m (T x)).ncard + 1 := by
  obtain ⟨k, h0, -, hk⟩ := (powerGraph_adj h).1 (hm.2 _ hx)
  rw [← power_one (T := T)] at hk hx
  rw [← power_one (T := T)]
  rw [← power_add] at hk
  -- the points before `x` whose edge does not end at `T x`
  have h1 : ∀ y, y ≠ power T 1 x → m y ≠ power T 1 x → (y ∈ Crossing T m (power T 1 x) ↔ y ∈ Crossing T m x) := by
    intro y hy hmy
    constructor
    · rintro ⟨i, j, h2, h3, h4⟩
      rw [← power_add] at h3 h4
      have h5 : i ≠ 0 := by rintro rfl; exact hy (by rw [← h3]; rfl)
      exact ⟨i - 1, j + 1, by omega, by rw [← h3]; exact power_congr (by omega), by rw [h4]; push_cast; rfl⟩
    · rintro ⟨i, j, h2, h3, h4⟩
      have h5 : j ≠ 1 := by rintro rfl; exact hmy (by rw [h4]; rfl)
      refine ⟨i + 1, j - 1, by omega, ?_, ?_⟩
      · rw [← power_add, ← h3]; exact power_congr (by omega)
      · rw [← power_add, h4]; exact power_congr (by omega)
  have hz : m (power T (k + 1) x) = power T 1 x := by rw [hk]; exact hm.1 _
  rcases lt_or_gt_of_ne h0 with h2 | h2
  · -- the other end is not after `x`
    right
    have h3 : Crossing T m x = insert (power T (k + 1) x) (Crossing T m (power T 1 x)) := by
      ext y
      rw [mem_insert_iff]
      by_cases h4 : y = power T (k + 1) x
      · subst h4
        exact iff_of_true ⟨(-(k + 1)).toNat, 1, one_pos, power_congr (by omega), hz⟩ (.inl rfl)
      · by_cases h5 : y = power T 1 x
        · subst h5
          refine iff_of_false ?_ (not_or.2 ⟨h4, ?_⟩)
          · rintro ⟨i, j, -, h6, -⟩; have := h.inj h6; omega
          · rintro ⟨i, j, h6, -, h7⟩
            rw [← hk, ← power_add] at h7; have := h.inj h7; omega
        · rw [h1 y h5 fun h6 => h4 (by rw [hk, ← h6, hm.1]), or_iff_right h4]
    have h4 : power T (k + 1) x ∉ Crossing T m (power T 1 x) := by
      rintro ⟨i, j, h5, -, h6⟩
      rw [hz, ← power_add] at h6; have := h.inj h6; omega
    rw [h3, ncard_insert_of_notMem h4 (finite_crossing h hm _)]
  · -- the other end is after `T x`
    left
    have h3 : Crossing T m (power T 1 x) = insert (power T 1 x) (Crossing T m x) := by
      ext y
      rw [mem_insert_iff]
      by_cases h4 : y = power T 1 x
      · subst h4
        exact iff_of_true ⟨0, k.toNat, by omega, rfl, by rw [← power_add, ← hk]; exact power_congr (by omega)⟩ (.inl rfl)
      · by_cases h5 : y = power T (k + 1) x
        · subst h5
          refine iff_of_false ?_ (not_or.2 ⟨h4, ?_⟩)
          · rintro ⟨i, j, -, h6, -⟩; rw [← power_add] at h6; have := h.inj h6; omega
          · rintro ⟨i, j, -, h6, -⟩; have := h.inj h6; omega
        · rw [h1 y h4 fun h6 => h5 (by rw [hk, ← h6, hm.1]), or_iff_right h4]
    have h4 : power T 1 x ∉ Crossing T m x := by
      rintro ⟨i, j, -, h6, -⟩; have := h.inj h6; omega
    rw [h3, ncard_insert_of_notMem h4 (finite_crossing h hm _)]

/-- **The last part of Proposition 3.** If `T ^ 2` is ergodic, then no Borel matching covers almost every vertex. -/
theorem no_matching [MeasurableEq X] [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) (h : Aperiodic T)
    (hr : 0 < r) (herg : Ergodic (T ∘ T) μ) (hm : IsMatching (powerGraph T r) m) (hmm : Measurable m) : ¬∀ᵐ x ∂μ, m x ≠ x := by
  intro hcov
  have hG := (powerGraph_isGivenBy (r := r) hT h hr).isGraph (powerGraph_finite h)
  set R := (powerGraph_isGivenBy (r := r) hT h hr).toRel
  have hR : ∀ x (k : ℤ), R.r x (power T k x) := fun x k => (powerGraph_reachable h hr).2 ⟨k, rfl⟩
  -- the points with an even number of crossing edges
  have h1 : Measurable fun x => ((Crossing T m x).encard : ℝ≥0∞) := by
    refine R.measurable_encard measurable_id (S := fun x y => y ∈ Crossing T m x) ?_ ?_
    · refine Measurable.exists fun i => Measurable.exists fun j => measurable_const.and (Measurable.and ?_ ?_)
      · exact ((power T (-i)).measurable.comp measurable_fst).eq measurable_snd
      · exact (hmm.comp measurable_snd).eq ((power T j).measurable.comp measurable_fst)
    · rintro x y ⟨i, -, -, rfl, -⟩; exact hR x _
  let Y : Set X := {x | Even (Crossing T m x).ncard}
  have hY : MeasurableSet Y := by
    have h2 : Y = (fun x => ((Crossing T m x).encard : ℝ≥0∞)) ⁻¹' ((fun n : ℕ => (n : ℝ≥0∞)) '' {n | Even n}) := by
      ext x
      have h3 := (finite_crossing h hm x).cast_ncard_eq
      simp only [Y, mem_ofPred_eq, mem_preimage, mem_image, ← h3]
      constructor
      · exact fun h4 => ⟨_, h4, rfl⟩
      · rintro ⟨n, h4, h5⟩
        have h6 : n = (Crossing T m x).ncard := by exact_mod_cast h5
        exact h6 ▸ h4
    rw [h2]
    exact h1 ((Set.to_countable _).image _).measurableSet
  have h2 : ∀ᵐ x ∂μ, (T x ∈ Y ↔ x ∉ Y) := by
    filter_upwards [hT.quasiMeasurePreserving.ae hcov] with x hx
    change Even _ ↔ ¬Even _
    rcases crossing_succ h hm hx with h3 | h3 <;> rw [h3, Nat.even_add_one]
    rw [not_not]
  have h3 : T ⁻¹' Y =ᵐ[μ] Yᶜ := by
    filter_upwards [h2] with x hx using hx
  have h4 : (T ∘ T) ⁻¹' Y =ᵐ[μ] Y := by
    filter_upwards [h2, hT.quasiMeasurePreserving.ae h2] with x hx hx'
    exact hx'.trans (by rw [hx, not_not])
  have h5 : μ.real Y = μ.real Yᶜ := by
    rw [← measureReal_congr h3, hT.measureReal_preimage hY.nullMeasurableSet]
  have h6 : μ.real Y = 1 / 2 := by
    have := probReal_add_probReal_compl (μ := μ) hY
    linarith
  rcases herg.toPreErgodic.measure_self_or_compl_eq_zero hY.nullMeasurableSet h4 with h7 | h7
  · rw [measureReal_def, h7] at h6; norm_num at h6
  · rw [h5, measureReal_def, h7] at h6; norm_num at h6

end Paper10
