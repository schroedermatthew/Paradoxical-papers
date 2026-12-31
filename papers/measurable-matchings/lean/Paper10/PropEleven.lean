import Paper10.DegreeThree

/-!
# Paper 10: a spectral condition for regular graphs (Proposition 11)

`tutteGap_of_null` says that (3) holds if almost every odd component of `G - A` has at least `d` outgoing edges, for every Borel set `A`.
If this is not true, then the odd components with some odd number `s > d` of vertices and some number `g ≤ d - 2` of outgoing edges have
positive measure, and the test functions show that the infimum `m₀` is at most the bound in (28).
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} {G : SimpleGraph X} {d : ℕ}

/-- The calculation for regular graphs needs only that almost every odd component has at least `d` outgoing edges. -/
theorem tutteGap_of_null [StandardBorelSpace X] [IsProbabilityMeasure μ] (hG : R.IsGraph G) (hd : 0 < d) (hreg : ∀ x, deg G x = d)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (h1 : Expands μ G c₀)
    (hnull : ∀ A, MeasurableSet A → ∀ s g : ℕ, g < d → μ (⋃₀ oddType G A s g) = 0) : TutteGap μ G (c₀ / d) := by
  obtain ⟨φ, hφ⟩ := exists_measurableEmbedding_real X
  intro A hA 𝒦 h𝒦 hOm
  -- the components with fewer than `d` outgoing edges
  let N : Set X := ⋃ s : ℕ, ⋃ g : Fin d, ⋃₀ oddType G A s g
  have hN : MeasurableSet N := MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun g => measurableSet_oddType hG hA
  have hN0 : μ N = 0 := measure_iUnion_null fun s => measure_iUnion_null fun g => hnull A hA s g g.2
  let 𝒥 : Set (Set X) := {K | K ∈ 𝒦 ∧ d ≤ (edgesOut G K).ncard}
  have h𝒥 : 𝒥 ⊆ 𝒦 := fun _ h => h.1
  have key : ∀ K ∈ 𝒦, ∀ x ∈ K, (x ∈ N ↔ K ∉ 𝒥) := by
    intro K hK x hx
    constructor
    · rintro h2 ⟨-, h3⟩
      obtain ⟨s, h2⟩ := mem_iUnion.1 h2
      obtain ⟨g, L, hL, hxL⟩ := mem_iUnion.1 h2
      obtain rfl : K = L := (mem_oddComps_iff (h𝒦 hK) hx).2.trans (mem_oddComps_iff hL.1 hxL).2.symm
      have := g.2
      rw [hL.2.2] at h3; omega
    · intro h2
      have h3 : (edgesOut G K).ncard < d := not_le.1 fun h => h2 ⟨hK, h⟩
      exact mem_iUnion.2 ⟨K.ncard, mem_iUnion.2 ⟨⟨_, h3⟩, K, ⟨h𝒦 hK, rfl, rfl⟩, hx⟩⟩
  have h2 : ⋃₀ 𝒥 = ⋃₀ 𝒦 \ N := by
    ext x
    exact ⟨fun ⟨K, hK, hx⟩ => ⟨⟨K, hK.1, hx⟩, fun h => (key K hK.1 x hx).1 h hK⟩,
      fun ⟨⟨K, hK, hx⟩, h⟩ => ⟨K, not_not.1 fun h' => h ((key K hK x hx).2 h'), hx⟩⟩
  have h3 : ⋃₀ (𝒦 \ 𝒥) ⊆ N := fun x ⟨K, hK, hx⟩ => (key K hK.1 x hx).2 hK.2
  have h4 : ⋃₀ (𝒦 \ 𝒥) = ⋃₀ 𝒦 ∩ N := by
    ext x
    exact ⟨fun ⟨K, hK, hx⟩ => ⟨⟨K, hK.1, hx⟩, (key K hK.1 x hx).2 hK.2⟩, fun ⟨⟨K, hK, hx⟩, h⟩ => ⟨K, ⟨hK, (key K hK x hx).1 h⟩, hx⟩⟩
  have hfam : R.IsFam 𝒦 := isFam_of_subset hG hA (h𝒦.trans oddComps_subset) hOm
  have hfam' : R.IsFam 𝒥 := isFam_of_subset hG hA ((h𝒥.trans h𝒦).trans oddComps_subset) (h2 ▸ hOm.diff hN)
  have hfam'' : R.IsFam (𝒦 \ 𝒥) := isFam_of_subset hG hA ((sdiff_subset.trans h𝒦).trans oddComps_subset) (h4 ▸ hOm.inter hN)
  -- neither the number of components nor the measures change
  have h5 : count μ 𝒦 = count μ 𝒥 := by
    rw [hfam.count_add hφ.injective hφ.measurable hfam' h𝒥 hfam'',
      nonpos_iff_eq_zero.1 (hfam''.count_le_sUnion.trans (measure_mono_null h3 hN0).le), add_zero]
  have h6 : (A ∪ ⋃₀ 𝒥 : Set X) =ᵐ[μ] (A ∪ ⋃₀ 𝒦 : Set X) := by
    rw [h2]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with x hx
    exact or_congr Iff.rfl ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
  have h7 := gap_of_edgesOut hG hd hreg hc₀ h1 hA (h𝒥.trans h𝒦) hfam'.measurableSet_sUnion fun K hK => hK.2
  rw [h5]
  rwa [measureReal_congr h6, measureReal_congr h6.compl] at h7

/-- The reduction. If the infimum `m₀` is positive and, for every Borel set `A`, almost every odd component of `G - A` has at least `d`
outgoing edges, then `G` has a Borel matching that covers almost every vertex. -/
theorem matching_of_null [StandardBorelSpace X] [IsProbabilityMeasure μ] {h : ℕ → PartialEquiv X X} (hG : IsGivenBy G μ h)
    (hfin : ∀ x, (G.neighborSet x).Finite) (hd : 0 < d) (hreg : ∀ x, deg G x = d) (h0 : 0 < lowest μ G)
    (hnull : ∀ A, MeasurableSet A → ∀ s g : ℕ, g < d → μ (⋃₀ oddType G A s g) = 0) :
    ∃ m : X → X, IsMatching G m ∧ Measurable m ∧ ∀ᵐ x ∂μ, m x ≠ x := by
  have hG' := hG.isGraph hfin
  have h1 : Expands μ G (lowest μ G) := expands_of_gap hG' hreg h0.le (spectralGap_lowest hG' hreg)
  refine theoremA_b hG hfin h0 h1 ?_ (div_pos h0 (by exact_mod_cast hd)) (tutteGap_of_null hG' hd hreg h0.le h1 hnull)
  simp only [hreg, lintegral_const, measure_univ, mul_one]
  exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)

/-- The right side of (28), with `s` for the least odd integer greater than `d`. -/
noncomputable def spectralBound (d s : ℕ) : ℝ := ((d : ℝ) - 2) / s * (1 - 1 / ((d : ℝ) - 1 - ((d : ℝ) - 2) / s))

/-- For `d = 2` condition (28) says `m₀ > 0`, and for `d = 3` it says `m₀ > 4 / 45`. -/
theorem spectralBound_values : IsLeast {n : ℕ | Odd n ∧ 2 < n} 3 ∧ spectralBound 2 3 = 0 ∧ IsLeast {n : ℕ | Odd n ∧ 3 < n} 5 ∧
    spectralBound 3 5 = 4 / 45 := by
  refine ⟨⟨⟨by decide, by norm_num⟩, fun n hn => hn.2⟩, by norm_num [spectralBound], ⟨⟨by decide, by norm_num⟩, fun n hn => ?_⟩, by
    norm_num [spectralBound]⟩
  obtain ⟨⟨k, rfl⟩, h⟩ := hn; omega

/-- **First-layer comparison, Section 9.1.** For degree at least three and a component
size above the degree, (28) strictly improves the first-layer coefficient. -/
theorem spectralBound_lt_first {d s : ℕ} (hd : 3 ≤ d) (hs : d < s) :
    spectralBound d s < ((d : ℝ) - 2) / s * (1 - 1 / (d : ℝ)) := by
  let q := ((d : ℝ) - 2) / s
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hds : (d : ℝ) < s := by exact_mod_cast hs
  have hs' : (0 : ℝ) < s := by linarith
  have hp : 0 < q := div_pos (by linarith) hs'
  have hq : q < 1 := (div_lt_one hs').2 (by linarith)
  change q * (1 - 1 / ((d : ℝ) - 1 - q)) < q * (1 - 1 / (d : ℝ))
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left (one_div_lt_one_div_of_lt (by linarith) (by linarith)) _) hp

variable [StandardBorelSpace X] [IsProbabilityMeasure μ] {h : ℕ → PartialEquiv X X}

/-- A set of odd components of positive measure contains one. -/
theorem type_facts (hG : R.IsGraph G) (hreg : ∀ x, deg G x = d) {A : Set X} {s g : ℕ} (hg : g < d) (hpos : μ (⋃₀ oddType G A s g) ≠ 0) :
    Odd s ∧ d < s ∧ g + 2 ≤ d := by
  obtain ⟨x, K, ⟨hK, rfl, rfl⟩, -⟩ := nonempty_of_measure_ne_zero hpos
  obtain ⟨-, -, -, hfin, hodd⟩ := hK
  exact ⟨hodd, odd_of_few_edgesOut hG.finite hreg hfin hodd hg⟩

/-- In a graph of degree two with `m₀ > 0` no set of components without outgoing edges has positive measure. -/
theorem null_of_no_edges (hG : R.IsGraph G) (hreg : ∀ x, deg G x = d) (h0 : ∀ x, μ {x} = 0) (hpos : 0 < lowest μ G) {A : Set X}
    (hA : MeasurableSet A) {s : ℕ} (hs : 0 < s) : μ (⋃₀ oddType G A s 0) = 0 := by
  obtain ⟨φ, hφ⟩ := exists_measurableEmbedding_real X
  by_contra h1
  have hfam : R.IsFam (oddType G A s 0) := isFam_of_subset hG hA (oddType_subset.trans oddComps_subset) (measurableSet_oddType hG hA)
  obtain ⟨𝒥, h2, h3, h4, h5⟩ := hfam.exists_small hφ.injective hφ.measurable h0 (ENNReal.toReal_pos h1 (measure_ne_top _ _))
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have h6 := cut_sUnion_le hG hφ.injective hφ.measurable h3 h2 hs
  rw [Nat.cast_zero, zero_div, zero_mul] at h6
  have h7 := expands_of_gap hG hreg hpos.le (spectralGap_lowest hG hreg) _ h3.measurableSet_sUnion
  have h8 : cut μ G (⋃₀ 𝒥) (⋃₀ 𝒥)ᶜ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) (measure_ne_top μ _))
      (cut_le hG (fun x => (hreg x).le) h3.measurableSet_sUnion.compl)
  have h9 := ENNReal.toReal_mono h8 h7
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos.le] at h9
  have h10 : (μ (⋃₀ 𝒥)ᶜ).toReal = 1 - μ.real (⋃₀ 𝒥) := probReal_compl_eq_one_sub h3.measurableSet_sUnion
  rw [h10] at h9
  have h11 : 0 < lowest μ G * μ.real (⋃₀ 𝒥) * (1 - μ.real (⋃₀ 𝒥)) := mul_pos (mul_pos hpos h4) (by linarith)
  exact absurd (h9.trans h6) (not_le.2 h11)

/-- **Proposition 11 (a spectral condition).** Let `G` be regular of degree `d ≥ 2` on an atomless probability space. Let `m₀` be the
infimum of `⟨Δ f, f⟩ / ‖f‖²` over all nonzero `f` in `L²(X, μ)` with integral zero, let `s` be the least odd integer greater than `d`, and
put `q = (d - 2) / s`. A Borel matching covers almost every vertex if `m₀ > q (1 - 1 / (d - 1 - q))`. -/
theorem proposition11 (hG : IsGivenBy G μ h) (hfin : ∀ x, (G.neighborSet x).Finite) (hd : 2 ≤ d) (hreg : ∀ x, deg G x = d)
    (h0 : ∀ x, μ {x} = 0) {s : ℕ} (hs : IsLeast {n : ℕ | Odd n ∧ d < n} s) (h28 : spectralBound d s < lowest μ G) :
    ∃ m : X → X, IsMatching G m ∧ Measurable m ∧ ∀ᵐ x ∂μ, m x ≠ x := by
  have hG' := hG.isGraph hfin
  have hds : d < s := hs.1.2
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  rcases eq_or_lt_of_le hd with rfl | hd3
  · -- degree two
    have h1 : 0 < lowest μ G := by
      have : spectralBound 2 s = 0 := by simp [spectralBound]
      rwa [this] at h28
    refine matching_of_null hG hfin two_pos hreg h1 fun A hA s' g hg => ?_
    by_contra h2
    obtain ⟨-, h3, h4⟩ := type_facts hG' hreg hg h2
    obtain rfl : g = 0 := by omega
    exact h2 (null_of_no_edges hG' hreg h0 h1 hA (by omega))
  · -- degree at least three
    set q : ℝ := ((d : ℝ) - 2) / s with hq
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd3
    have hds' : (d : ℝ) + 1 ≤ s := by exact_mod_cast hds
    have hq0 : 0 ≤ q := div_nonneg (by linarith) hs0.le
    have hq1 : q < 1 := (div_lt_one hs0).2 (by linarith)
    -- the bound for `q` in degree three
    have hq3 : d = 3 → q = 1 / 5 := by
      rintro rfl
      obtain rfl : s = 5 := hs.unique spectralBound_values.2.2.1
      rw [hq]; norm_num
    have hA1 : 1 < (d : ℝ) - 1 - q := by
      rcases eq_or_lt_of_le (show 3 ≤ d from hd3) with h3 | h4
      · rw [hq3 h3.symm, ← h3]; norm_num
      · have : (4 : ℝ) ≤ d := by exact_mod_cast h4
        linarith
    have hA2 : (d : ℝ) - 1 < (d - 1 - q) ^ 2 := by
      rcases eq_or_lt_of_le (show 3 ≤ d from hd3) with h3 | h4
      · rw [hq3 h3.symm, ← h3]; norm_num
      · have : (4 : ℝ) ≤ d := by exact_mod_cast h4
        nlinarith
    have h1 : 0 ≤ spectralBound d s := by
      rw [spectralBound, ← hq]
      refine mul_nonneg hq0 ?_
      rw [sub_nonneg, div_le_one (by linarith)]; exact hA1.le
    refine matching_of_null hG hfin (by omega) hreg (h1.trans_lt h28) fun A hA s' g hg => ?_
    by_contra h2
    obtain ⟨h3, h4, h5⟩ := type_facts hG' hreg hg h2
    refine absurd (lowest_le_of_type hG' (by omega) hreg h0 hA (by omega) (ENNReal.toReal_pos h2 (measure_ne_top _ _)) ?_ hA1 hA2)
      (not_le.2 h28)
    -- `g ≤ d - 2` and `s' ≥ s`
    have h6 : (s : ℝ) ≤ s' := by exact_mod_cast hs.2 ⟨h3, h4⟩
    have h7 : (g : ℝ) ≤ d - 2 := by
      have : (g : ℝ) + 2 ≤ d := by exact_mod_cast h5
      linarith
    calc (g : ℝ) / s' ≤ g / s := by gcongr
      _ ≤ q := by rw [hq]; gcongr

/-- **Proposition 11, degree three.** For `d = 3` it suffices that `m₀ > 132561 / 1708750`. -/
theorem proposition11_three (hG : IsGivenBy G μ h) (hfin : ∀ x, (G.neighborSet x).Finite) (hreg : ∀ x, deg G x = 3)
    (h0 : ∀ x, μ {x} = 0) (h1 : 132561 / 1708750 < lowest μ G) : ∃ m : X → X, IsMatching G m ∧ Measurable m ∧ ∀ᵐ x ∂μ, m x ≠ x := by
  have hG' := hG.isGraph hfin
  refine matching_of_null hG hfin (by norm_num) hreg (lt_trans (by norm_num) h1) fun A hA s g hg => ?_
  by_contra h2
  obtain ⟨⟨k, rfl⟩, h4, h5⟩ := type_facts hG' hreg hg h2
  have hpos := ENNReal.toReal_pos h2 (measure_ne_top _ _)
  -- a component without outgoing edges contradicts `m₀ > 0`
  rcases Nat.eq_zero_or_pos g with rfl | hg0
  · exact h2 (null_of_no_edges hG' hreg h0 (lt_trans (by norm_num) h1) hA (by omega))
  obtain rfl : g = 1 := by omega
  rcases eq_or_lt_of_le (show 2 ≤ k by omega) with rfl | hk
  · exact absurd (lowest_le_of_five hG' hreg h0 hA hpos) (not_le.2 h1)
  · -- at least seven vertices
    have h6 := lowest_le_of_type (q := 1 / 7) hG' (by norm_num) hreg h0 hA (by omega) hpos (by
      rw [Nat.cast_one]
      refine one_div_le_one_div_of_le (by norm_num) ?_
      exact_mod_cast (show 7 ≤ 2 * k + 1 by omega)) (by norm_num) (by norm_num)
    norm_num at h6
    have := Five.lt_lam
    rw [Five.lam] at this
    linarith

end Paper10
