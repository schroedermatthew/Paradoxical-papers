import Paper10.Amenable
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Paper 10: Kesten's theorem (Section 9)

Let `S` be a finite symmetric set of generators of a group `Γ` that is not amenable. Then there is a number `κ < |S|` with
`∑ ∑ b(g) b(s g) ≤ κ ∑ b(g)²` for all functions `b ≥ 0` on `Γ`, where the first sum is over `s ∈ S` (`kesten`). The proof applies the
isoperimetric inequality to the sets `{b² > t}` and integrates over `t`. The same estimate holds for every action of `Γ` on a set with finite
stabilizers (`kesten_action`).
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {Γ : Type*} [Group Γ]

section Coarea

variable {φ : Γ → ℝ}

/-- The number of points of a set as a sum. -/
theorem encard_eq_tsum {N : Type*} (A : Set N) : (A.encard : ℝ≥0∞) = ∑' n, A.indicator (fun _ => (1 : ℝ≥0∞)) n := by
  let _ : MeasurableSpace N := ⊤
  rw [← Measure.count_apply (MeasurableSet.of_discrete (s := A)), ← lintegral_count, lintegral_indicator MeasurableSet.of_discrete,
    setLIntegral_const, one_mul]

variable [Countable Γ]

/-- The integral over `t > 0` of the number of the points `g` with `v(g) ≤ t < φ(g)`. -/
theorem lintegral_level (φ v : Γ → ℝ) (hv : ∀ g, 0 ≤ v g) :
    ∫⁻ t in Ioi (0 : ℝ), ({g | v g ≤ t ∧ t < φ g}.encard : ℝ≥0∞) = ∑' g, ENNReal.ofReal (φ g - v g) := by
  have h1 : ∀ t : ℝ, ({g | v g ≤ t ∧ t < φ g}.encard : ℝ≥0∞) = ∑' g, (Ico (v g) (φ g)).indicator (fun _ => (1 : ℝ≥0∞)) t := fun t => by
    rw [encard_eq_tsum]
    exact tsum_congr fun g => by simp only [indicator_apply, mem_ofPred_eq, mem_Ico]
  rw [lintegral_congr h1, lintegral_tsum fun g => (measurable_const.indicator measurableSet_Ico).aemeasurable]
  refine tsum_congr fun g => ?_
  rw [lintegral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico, setLIntegral_const, one_mul]
  -- the point zero does not matter
  refine le_antisymm ((measure_mono inter_subset_left).trans Real.volume_Ico.le) ?_
  rw [← Real.volume_Ioo]
  exact measure_mono fun t ht => ⟨⟨ht.1.le, ht.2⟩, (hv g).trans_lt ht.1⟩

/-- **The coarea inequality.** -/
theorem coarea {S : Finset Γ} {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ F : Finset Γ, ε * F.card ≤ ∑ s ∈ S, ({g | g ∈ F ∧ s * g ∉ F}.ncard : ℝ))
    (h0 : ∀ g, 0 ≤ φ g) (hφ : Summable φ) :
    ENNReal.ofReal ε * ∑' g, ENNReal.ofReal (φ g) ≤ ∑ s ∈ S, ∑' g, ENNReal.ofReal (φ g - φ (s * g)) := by
  have h1 : ∑' g, ENNReal.ofReal (φ g) = ∫⁻ t in Ioi (0 : ℝ), ({g | 0 ≤ t ∧ t < φ g}.encard : ℝ≥0∞) := by
    rw [lintegral_level φ (fun _ => 0) fun _ => le_rfl]; simp only [sub_zero]
  have hmeas : ∀ v : Γ → ℝ, Measurable fun t : ℝ => ({g | v g ≤ t ∧ t < φ g}.encard : ℝ≥0∞) := fun v => by
    have h2 : (fun t : ℝ => ({g | v g ≤ t ∧ t < φ g}.encard : ℝ≥0∞)) = fun t => ∑' g, (Ico (v g) (φ g)).indicator (fun _ => (1 : ℝ≥0∞)) t := by
      funext t; rw [encard_eq_tsum]; exact tsum_congr fun g => by simp only [indicator_apply, mem_ofPred_eq, mem_Ico]
    rw [h2]; exact Measurable.tsum fun g => measurable_const.indicator measurableSet_Ico
  rw [h1, ← lintegral_const_mul _ (hmeas fun _ => 0), Finset.sum_congr rfl fun s _ => (lintegral_level φ (fun g => φ (s * g)) fun g => h0 _).symm,
    ← lintegral_finsetSum _ fun s _ => hmeas _]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  -- the level set is finite
  have hfin : {g | t < φ g}.Finite := by
    have h2 := hφ.tendsto_cofinite_zero.eventually (gt_mem_nhds ht)
    refine (Filter.eventually_cofinite.1 h2).subset fun g hg => not_lt.2 (le_of_lt hg)
  have h2 := h hfin.toFinset
  have e1 : ∀ s : Γ, {g | g ∈ hfin.toFinset ∧ s * g ∉ hfin.toFinset} = {g | φ (s * g) ≤ t ∧ t < φ g} := fun s => by
    ext g; simp only [Finite.mem_toFinset, mem_ofPred_eq, not_lt]; exact and_comm
  have e2 : {g | 0 ≤ t ∧ t < φ g} = {g | t < φ g} := by ext g; exact ⟨fun h => h.2, fun h => ⟨(mem_Ioi.1 ht).le, h⟩⟩
  have hf : ∀ s : Γ, {g | φ (s * g) ≤ t ∧ t < φ g}.Finite := fun s => hfin.subset fun g hg => hg.2
  simp only [e1] at h2
  rw [e2, ← hfin.cast_ncard_eq, ncard_eq_toFinset_card _ hfin]
  calc ENNReal.ofReal ε * ((hfin.toFinset.card : ℕ∞) : ℝ≥0∞) = ENNReal.ofReal (ε * hfin.toFinset.card) := by
        rw [ENNReal.ofReal_mul hε, ENNReal.ofReal_natCast]; rfl
    _ ≤ ENNReal.ofReal (∑ s ∈ S, ({g | φ (s * g) ≤ t ∧ t < φ g}.ncard : ℝ)) := ENNReal.ofReal_le_ofReal h2
    _ = ∑ s ∈ S, ({g | φ (s * g) ≤ t ∧ t < φ g}.encard : ℝ≥0∞) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Nat.cast_nonneg _]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [ENNReal.ofReal_natCast, ← (hf s).cast_ncard_eq]; rfl

/-- The estimate for square summable functions, with the constant `|S| - ε² / (8 |S|)`. -/
theorem kesten_real {S : Finset Γ} (hS : 0 < S.card) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ F : Finset Γ, ε * F.card ≤ ∑ s ∈ S, ({g | g ∈ F ∧ s * g ∉ F}.ncard : ℝ)) {b : Γ → ℝ} (h0 : ∀ g, 0 ≤ b g)
    (hb : Summable fun g => b g ^ 2) : (∀ s : Γ, Summable fun g => b g * b (s * g)) ∧
      ∑ s ∈ S, ∑' g, b g * b (s * g) ≤ (S.card - ε ^ 2 / (8 * S.card)) * ∑' g, b g ^ 2 := by
  have hn : (0 : ℝ) < S.card := by exact_mod_cast hS
  have hbs : ∀ s : Γ, Summable fun g => b (s * g) ^ 2 := fun s => (Equiv.mulLeft s).summable_iff.2 hb
  have hts : ∀ s : Γ, ∑' g, b (s * g) ^ 2 = ∑' g, b g ^ 2 := fun s => (Equiv.mulLeft s).tsum_eq fun g => b g ^ 2
  have h1 : ∀ s : Γ, Summable fun g => b g * b (s * g) := fun s => by
    refine Summable.of_nonneg_of_le (fun g => mul_nonneg (h0 _) (h0 _)) (fun g => ?_) (hb.add (hbs s))
    nlinarith [sq_nonneg (b g - b (s * g)), mul_nonneg (h0 g) (h0 (s * g))]
  refine ⟨h1, ?_⟩
  set B := ∑' g, b g ^ 2 with hB
  set θ := ε / (4 * S.card) with hθ
  have hθ0 : 0 < θ := by positivity
  -- the pointwise bound
  let r : Γ → Γ → ℝ := fun s g => (1 / (2 * θ) + θ) * (b g ^ 2 + b (s * g) ^ 2) - 1 / θ * (b g * b (s * g))
  have hr : ∀ s g, b g ^ 2 - b (s * g) ^ 2 ≤ r s g ∧ 0 ≤ r s g := fun s g => by
    set x := b g
    set y := b (s * g)
    have hx : 0 ≤ x := h0 _
    have hy : 0 ≤ y := h0 _
    have h2 : r s g = 1 / (2 * θ) * ((x - y) - θ * (x + y)) ^ 2 + (x - y) * (x + y) + θ / 2 * (x - y) ^ 2 := by
      change (1 / (2 * θ) + θ) * (x ^ 2 + y ^ 2) - 1 / θ * (x * y) = _
      field_simp; ring
    have h3 : r s g = 1 / (2 * θ) * (x - y) ^ 2 + θ * (x ^ 2 + y ^ 2) := by
      change (1 / (2 * θ) + θ) * (x ^ 2 + y ^ 2) - 1 / θ * (x * y) = _
      field_simp; ring
    constructor
    · rw [h2]
      have h4 : 0 ≤ 1 / (2 * θ) * ((x - y) - θ * (x + y)) ^ 2 := by positivity
      have h5 : 0 ≤ θ / 2 * (x - y) ^ 2 := by positivity
      nlinarith
    · rw [h3]; positivity
  have hrs : ∀ s, Summable (r s) := fun s => ((hb.add (hbs s)).mul_left _).sub ((h1 s).mul_left _)
  have hrt : ∀ s, ∑' g, r s g = (1 / θ + 2 * θ) * B - 1 / θ * ∑' g, b g * b (s * g) := fun s => by
    change ∑' g, ((1 / (2 * θ) + θ) * (b g ^ 2 + b (s * g) ^ 2) - 1 / θ * (b g * b (s * g))) = _
    rw [((hb.add (hbs s)).mul_left _).tsum_sub ((h1 s).mul_left _), tsum_mul_left, tsum_mul_left, hb.tsum_add (hbs s), hts, ← hB]
    field_simp; ring
  -- the coarea inequality in real numbers
  have h2 := coarea (φ := fun g => b g ^ 2) hε.le h (fun g => sq_nonneg _) hb
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun g => sq_nonneg _) hb, ← ENNReal.ofReal_mul hε.le] at h2
  have h3 : ENNReal.ofReal (ε * B) ≤ ENNReal.ofReal (∑ s ∈ S, ∑' g, r s g) := by
    refine h2.trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun s _ => tsum_nonneg fun g => (hr s g).2]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun g => (hr s g).2) (hrs s)]
    exact tsum_le_tsum fun g => ENNReal.ofReal_le_ofReal (hr s g).1
  have h4 := (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun s _ => tsum_nonneg fun g => (hr s g).2)).1 h3
  rw [Finset.sum_congr rfl fun s _ => hrt s, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h4
  set Y := ∑ s ∈ S, ∑' g, b g * b (s * g) with hY
  have h5 : θ * (ε * B) ≤ θ * (S.card * ((1 / θ + 2 * θ) * B) - 1 / θ * Y) := mul_le_mul_of_nonneg_left h4 hθ0.le
  have h6 : θ * (S.card * ((1 / θ + 2 * θ) * B) - 1 / θ * Y) = S.card * (1 + 2 * θ ^ 2) * B - Y := by field_simp
  have h7 : (S.card - ε ^ 2 / (8 * S.card)) * B = S.card * (1 + 2 * θ ^ 2) * B - θ * (ε * B) := by rw [hθ]; field_simp; ring
  rw [h7]; linarith

/-- **Kesten's theorem.** -/
theorem kesten {S : Finset Γ} (hS : IsGenerating S) (hΓ : ¬Amenable Γ) :
    ∃ κ : ℝ, 0 < κ ∧ κ < S.card ∧ ∀ b : Γ → ℝ≥0∞, ∑ s ∈ S, ∑' g, b g * b (s * g) ≤ ENNReal.ofReal κ * ∑' g, b g ^ 2 := by
  obtain ⟨ε, hε, h⟩ := exists_isoperimetric hS hΓ
  -- a set with one point shows that `ε ≤ |S|`
  have h1 : ε ≤ S.card := by
    have h2 := h {1}
    rw [Finset.card_singleton, Nat.cast_one, mul_one] at h2
    refine h2.trans ((Finset.sum_le_card_nsmul S _ 1 fun s _ => ?_).trans (by rw [nsmul_eq_mul, mul_one]))
    have h3 : {g | g ∈ ({1} : Finset Γ) ∧ s * g ∉ ({1} : Finset Γ)} ⊆ {1} := fun g hg => Finset.mem_singleton.1 hg.1
    exact_mod_cast (ncard_le_ncard h3 (toFinite _)).trans (ncard_singleton _).le
  have hn : (0 : ℝ) < S.card := hε.trans_le h1
  have hκ : 0 < (S.card : ℝ) - ε ^ 2 / (8 * S.card) := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]; nlinarith
  refine ⟨S.card - ε ^ 2 / (8 * S.card), hκ, sub_lt_self _ (by positivity), fun b => ?_⟩
  by_cases hb : ∑' g, b g ^ 2 = ∞
  · rw [hb, ENNReal.mul_top (ENNReal.ofReal_pos.2 hκ).ne']; exact le_top
  -- square summable functions have finite values
  have hfin : ∀ g, b g ≠ ∞ := fun g h2 => hb (top_unique (by
    calc (∞ : ℝ≥0∞) = b g ^ 2 := by rw [h2]; simp
      _ ≤ ∑' g, b g ^ 2 := le_tsum (fun g => b g ^ 2) g))
  have h2 : ∀ g, b g ^ 2 = ENNReal.ofReal ((b g).toReal ^ 2) := fun g => by
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfin g)]
  have h3 : Summable fun g => (b g).toReal ^ 2 := by
    refine (ENNReal.summable_toReal hb).congr fun g => ENNReal.toReal_pow _ _
  obtain ⟨h4, h5⟩ := kesten_real (by exact_mod_cast hn) hε h (fun g => ENNReal.toReal_nonneg) h3
  have h6 : ∀ s : Γ, ∑' g, b g * b (s * g) = ENNReal.ofReal (∑' g, (b g).toReal * (b (s * g)).toReal) := fun s => by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun g => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (h4 s)]
    refine tsum_congr fun g => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfin _), ENNReal.ofReal_toReal (hfin _)]
  rw [Finset.sum_congr rfl fun s _ => h6 s, ← ENNReal.ofReal_sum_of_nonneg fun s _ => tsum_nonneg fun g =>
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, tsum_congr h2, ← ENNReal.ofReal_tsum_of_nonneg (fun g => sq_nonneg _) h3,
    ← ENNReal.ofReal_mul hκ.le]
  exact ENNReal.ofReal_le_ofReal h5

end Coarea

section Action

variable {N : Type*} [MulAction Γ N]

/-- A sum over an orbit, counted with multiplicities. -/
theorem tsum_smul (h : N → ℝ≥0∞) (m : N) : ∑' g : Γ, h (g • m) = ∑' n, h n * ({g : Γ | g • m = n}.encard : ℝ≥0∞) := by
  classical
  have h1 : ∀ n, h n * ({g : Γ | g • m = n}.encard : ℝ≥0∞) = ∑' g : Γ, if g • m = n then h n else 0 := fun n => by
    rw [encard_eq_tsum, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun g => ?_
    simp only [indicator_apply, mem_ofPred_eq, mul_ite, mul_one, mul_zero]
  rw [tsum_congr h1, tsum_comm]
  refine tsum_congr fun g => ?_
  rw [tsum_eq_single (g • m) fun n hn => ite_eq_right (Ne.symm hn), ite_eq_left rfl]

/-- The elements that map `m` to `n` are a coset of the stabilizer. -/
theorem encard_coset {m n : N} (h : ∃ g : Γ, g • m = n) : {g : Γ | g • m = n}.encard = (MulAction.stabilizer Γ m : Set Γ).encard := by
  obtain ⟨g₀, rfl⟩ := h
  have h1 : {g : Γ | g • m = g₀ • m} = (fun g => g₀ * g) '' (MulAction.stabilizer Γ m : Set Γ) := by
    ext g
    constructor
    · intro hg
      refine ⟨g₀⁻¹ * g, ?_, mul_inv_cancel_left g₀ g⟩
      rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, mul_smul, show g • m = g₀ • m from hg, inv_smul_smul]
    · rintro ⟨g', hg', rfl⟩
      rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff] at hg'
      change (g₀ * g') • m = g₀ • m
      rw [mul_smul, hg']
  rw [h1, (mul_right_injective g₀).encard_image]

/-- **Decomposition into orbits.** If all stabilizers are finite, a sum over the set is a sum over the group for one point in every orbit. -/
theorem tsum_orbits (hfin : ∀ n : N, (MulAction.stabilizer Γ n : Set Γ).Finite) (h : N → ℝ≥0∞) :
    ∑' n, h n = ∑' ω : MulAction.orbitRel.Quotient Γ N,
      ((MulAction.stabilizer Γ (Quotient.out ω) : Set Γ).encard : ℝ≥0∞)⁻¹ * ∑' g : Γ, h (g • Quotient.out ω) := by
  classical
  simp only [tsum_smul, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun n => ?_
  -- only the orbit of `n` contributes
  have h1 : ∃ g : Γ, g • Quotient.out (Quotient.mk (MulAction.orbitRel Γ N) n) = n := by
    have h2 : (MulAction.orbitRel Γ N) (Quotient.out (Quotient.mk (MulAction.orbitRel Γ N) n)) n := Quotient.mk_out n
    obtain ⟨g, hg⟩ := (MulAction.orbitRel Γ N).symm h2
    exact ⟨g, hg⟩
  rw [tsum_eq_single (Quotient.mk (MulAction.orbitRel Γ N) n), encard_coset h1]
  · set c := (MulAction.stabilizer Γ (Quotient.out (Quotient.mk (MulAction.orbitRel Γ N) n)) : Set Γ)
    have hc0 : (c.encard : ℝ≥0∞) ≠ 0 := by
      have h2 : c.encard ≠ 0 := encard_ne_zero.2 ⟨1, one_mem _⟩
      exact_mod_cast h2
    have hc1 : (c.encard : ℝ≥0∞) ≠ ∞ := by rw [← (hfin _).cast_ncard_eq]; exact ENNReal.natCast_ne_top _
    rw [mul_left_comm, ENNReal.inv_mul_cancel hc0 hc1, mul_one]
  · intro ω hω
    have h2 : {g : Γ | g • Quotient.out ω = n} = ∅ := by
      refine eq_empty_of_forall_notMem fun g hg => hω ?_
      rw [← Quotient.out_eq ω]
      exact Quotient.sound ((MulAction.orbitRel Γ N).symm ⟨g, hg⟩)
    rw [h2, encard_empty]; simp

/-- **The estimate for actions with finite stabilizers.** -/
theorem kesten_action (hfin : ∀ n : N, (MulAction.stabilizer Γ n : Set Γ).Finite) {S : Finset Γ} {κ : ℝ≥0∞}
    (h : ∀ b : Γ → ℝ≥0∞, ∑ s ∈ S, ∑' g, b g * b (s * g) ≤ κ * ∑' g, b g ^ 2) (a : N → ℝ≥0∞) :
    ∑ s ∈ S, ∑' n, a n * a (s • n) ≤ κ * ∑' n, a n ^ 2 := by
  rw [Finset.sum_congr rfl fun s _ => tsum_orbits hfin fun n => a n * a (s • n), tsum_orbits hfin fun n => a n ^ 2, ← ENNReal.tsum_mul_left,
    ← Summable.tsum_finsetSum fun s _ => CompleteLattice.summable]
  refine tsum_le_tsum fun ω => ?_
  change ∑ s ∈ S, _ * _ ≤ κ * (_ * _)
  rw [← Finset.mul_sum, mul_left_comm]
  refine mul_le_mul' le_rfl ?_
  have h1 := h fun g => a (g • Quotient.out ω)
  simp only [mul_smul] at h1
  exact h1

end Action

end Paper10
