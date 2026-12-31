import Paper11.Refine
import Paper11.SliceHeights

/-!
# Paper 11: comparing the laws in a prescribed pair (Section 11.3, steps 1 to 3)

The heights of the slices are spread over a long interval around the means which the functional `λ` prescribes. Then the laws of the heights on two unions of rectangles differ by little
more than their means. On a prescribed pair the difference of the means is computed from formula (9), and Lemma 18 gives a map with small differences of heights.
-/

namespace Paper11

open Set Function Topology MeasureTheory Paper3 PartialForests BlockTreeSpec Charges Word
open scoped ENNReal

namespace Star

variable {p : Par} {n q : ℕ} (X : Star p n q)

theorem mass_real_pos {U : Set X.V} (hU : IsClopen U) (hne : U.Nonempty) : (0 : ℝ) < ((X.val 0 U).1 : ℝ) := (X.fillsOn_val 0).pos U (subset_univ _) hU hne

/-- **Heights with prescribed means.** The laws of the heights on two unions of rectangles over the cells of level `m`, the first one shifted by a bounded number, have a distance at
most the difference of the means plus `ε₀`. -/
theorem exists_spread (R : Set X.V) (m : ℕ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) {T : ℝ} (hT : 0 ≤ T) : ∃ H : Cube → ℝ, IsLocallyConstant H ∧
    ∀ (U V : Set X.V) (a b : Word m → X.K), X.Even U a → X.Even V b → U.Nonempty → V.Nonempty → ∀ t : ℝ, |t| ≤ T →
      qdist (heightLaw X.vol U fun v => H (X.newC v) + t) (heightLaw X.vol V fun v => H (X.newC v) + 0) ≤
        ENNReal.ofReal (|(X.lam R (X.val 0 U).2.2 / ((X.val 0 U).1 : ℝ) + t) - X.lam R (X.val 0 V).2.2 / ((X.val 0 V).1 : ℝ)| + ε₀) := by
  let s : Word m → ℝ := fun w => X.lam R (X.N.θ (cyl w)) / (X.N.ρ (cyl w) : ℝ)
  -- the bound of the shifts, the length of the interval and the number of its parts
  let B : ℝ := ∑ w, |s w| + T
  have hB0 : 0 ≤ B := add_nonneg (Finset.sum_nonneg fun w _ => abs_nonneg _) hT
  have hs : ∀ w t, |t| ≤ T → |s w + t| ≤ B := fun w t ht =>
    (abs_add_le _ _).trans (add_le_add (Finset.single_le_sum (f := fun w => |s w|) (fun w _ => abs_nonneg _) (Finset.mem_univ w)) ht)
  let N : ℝ := 4 * B ^ 2 / ε₀ + 2 * B + 1
  have hN1 : 0 ≤ 4 * B ^ 2 / ε₀ := by positivity
  have hN : 2 * B < N := by change 2 * B < 4 * B ^ 2 / ε₀ + 2 * B + 1; linarith
  have hN0 : 0 < N := by linarith
  have h1 : 2 * B ^ 2 / N ≤ ε₀ / 2 := by
    rw [div_le_iff₀ hN0]
    have h2 : 4 * B ^ 2 / ε₀ ≤ N := by change 4 * B ^ 2 / ε₀ ≤ 4 * B ^ 2 / ε₀ + 2 * B + 1; linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (half_pos hε₀).le
    calc 2 * B ^ 2 = ε₀ / 2 * (4 * B ^ 2 / ε₀) := by field_simp; ring
      _ ≤ _ := h3
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * N / ε₀)
  have hM0 : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
  have hM0' : 0 < M := by exact_mod_cast hM0
  have h2 : N / M ≤ ε₀ / 2 := by
    rw [div_le_iff₀ hM0]
    have h3 := (div_lt_iff₀ hε₀).1 hM
    linarith
  obtain ⟨H, Q, hH, hQ, hQd, hQu, hQv, hx⟩ := X.exists_height s N hM0'
  refine ⟨H, hH, fun U V a b hU hV hUne hVne t ht => ?_⟩
  have hw : ∀ {U : Set X.V} {a : Word m → X.K}, X.Even U a → U.Nonempty → (∀ w, (0 : ℝ) ≤ ((a w * X.N.ρ (cyl w) / (X.val 0 U).1 : X.K) : ℝ)) ∧
      ∑ w, ((a w * X.N.ρ (cyl w) / (X.val 0 U).1 : X.K) : ℝ) = 1 := fun {U a} hU hne => by
    have h0 : 0 < (X.val 0 U).1 := (X.fillsOn_val 0).pos U (subset_univ _) hU.clopen hne
    refine ⟨fun w => ?_, ?_⟩
    · have h3 : 0 ≤ a w * X.N.ρ (cyl w) / (X.val 0 U).1 := div_nonneg (mul_nonneg (hU.nonneg w) (X.N.fills.nonneg (subset_univ _) (isClopen_cyl w))) h0.le
      exact h3
    · rw [← AddSubmonoidClass.coe_finsetSum, ← Finset.sum_div, ← hU.total, div_self h0.ne']; rfl
  obtain ⟨hwU, hwU1⟩ := hw hU hUne
  obtain ⟨hwV, hwV1⟩ := hw hV hVne
  rw [hU.heights hUne hN0 hM0' hH hQ hQd hQu hQv hx t, hV.heights hVne hN0 hM0' hH hQ hQd hQu hQv hx 0]
  refine (qdist_mix_mids hwU hwU1 (fun w => hs w t ht) hwV hwV1 (fun w => hs w 0 (by rw [abs_zero]; exact hT)) hN hM0').trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hU.mean hUne R t, hV.mean hVne R 0, add_zero]
  exact add_le_add le_rfl (by linarith)

/-! ### The means in a prescribed pair -/

theorem cs_preimage (e : Bool) {U : Set X.V} (hs : U ⊆ range (X.ce e)) : X.cs e (Subtype.val '' (X.ce e ⁻¹' U)) = U := by
  rw [cs, preimage_image_eq _ Subtype.val_injective, image_preimage_eq_of_subset hs]

theorem isClopen_cell_preimage (e : Bool) {U : Set X.V} (hU : IsClopen U) : IsClopen (Subtype.val '' (X.ce e ⁻¹' U)) :=
  (X.emb_val e).isClopen_image (hU.preimage (X.emb_ce e).cont)

/-- The adjusted second charge of a set of centers. -/
theorem val_shift (e : Bool) (j : Fin p.d) {U : Set X.V} (hU : IsClopen U) (hs : U ⊆ range (X.ce e)) :
    X.val (X.shift e j) U = X.val 0 U + (0, X.shift e j • X.mark (Subtype.val '' (X.ce e ⁻¹' U))) := by
  have h1 := X.isClopen_cell_preimage e hU
  have h2 : Subtype.val '' (X.ce e ⁻¹' U) ⊆ X.arm e 0 := by rintro _ ⟨c, -, rfl⟩; exact c.2
  have h3 : X.sideMul e (X.shift e j) = X.shift e j := by cases e <;> rfl
  have h4 : X.sideMul e 0 = 0 := by cases e <;> rfl
  conv_lhs => rw [← X.cs_preimage e hs]
  conv_rhs => rw [← X.cs_preimage e hs]
  rw [val_cs, val_cs, inter_eq_right.2 h2, h3, h4, X.cs_preimage e hs, X.cellVal_apply _ h1]

/-- The difference of the coefficients as a real number. -/
noncomputable def gap (n : ℕ) (e : Bool) (j : Fin p.d) : ℝ := if e then 0 else (coef n j : ℝ) - (coef n (0 : Fin p.d) : ℝ)

theorem coe_shift (e : Bool) (j : Fin p.d) : ((X.shift e j : X.K) : ℝ) = gap n e j := by
  cases e
  · change (((coef n j - coef n (0 : Fin p.d) : ℤ) : X.K) : ℝ) = (coef n j : ℝ) - (coef n (0 : Fin p.d) : ℝ)
    push_cast; rfl
  · rfl

/-- **Formula (11).** The means of the two charges in a prescribed pair. -/
theorem lam_target (R : Set X.V) (e : Bool) (j : Fin p.d) {U V : Set X.V} (hU : IsClopen U) (hs : U ⊆ range (X.ce e)) (h : X.val (X.shift e j) U = X.val 0 V) :
    X.lam R (X.val 0 V).2.2 = X.lam R (X.val 0 U).2.2 + gap n e j * (X.vol (U ∩ X.LV ∩ R)).toReal := by
  have h1 : (X.val 0 V).2.2 = (X.val 0 U).2.2 + X.shift e j • (X.mark (Subtype.val '' (X.ce e ⁻¹' U))).2 := by
    rw [← h, X.val_shift e j hU hs]; rfl
  rw [h1, map_add, X.lam_smul, coe_shift]
  cases e
  · rw [X.lam_mark R (X.isClopen_cell_preimage false hU), X.cs_preimage false hs]
  · rw [show gap n true j = 0 from rfl, zero_mul, zero_mul]

theorem abs_gap_le (e : Bool) (j : Fin p.d) : |gap n e j| ≤ p.d := by
  cases e
  · change |(coef n j : ℝ) - (coef n (0 : Fin p.d) : ℝ)| ≤ p.d
    have h1 : ∀ i : Fin p.d, (coef n i : ℝ) = if i.1 < n then (p.d : ℝ) - n else -(n : ℝ) := fun i => by rw [coef]; split_ifs <;> push_cast <;> rfl
    have h2 : (0 : ℝ) ≤ p.d := Nat.cast_nonneg _
    rw [h1, h1]
    split_ifs
    · rw [sub_self, abs_zero]; exact h2
    · rw [show (p.d : ℝ) - n - -(n : ℝ) = p.d by ring, abs_of_nonneg h2]
    · rw [show -(n : ℝ) - ((p.d : ℝ) - n) = -p.d by ring, abs_neg, abs_of_nonneg h2]
    · rw [sub_self, abs_zero]; exact h2
  · change |(0 : ℝ)| ≤ p.d
    rw [abs_zero]; exact Nat.cast_nonneg _

/-- **One prescribed pair** (Section 11.3, step 3). The set `W` contains `L ∩ R`, and its indicator function `g` is constant on the source. The source height is increased by
`(c_j - c_1) g`. -/
theorem exists_matched (R : Set X.V) {m : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) {H : Cube → ℝ} (hH : IsLocallyConstant H)
    (hHd : ∀ (U V : Set X.V) (a b : Word m → X.K), X.Even U a → X.Even V b → U.Nonempty → V.Nonempty → ∀ t : ℝ, |t| ≤ p.d →
      qdist (heightLaw X.vol U fun v => H (X.newC v) + t) (heightLaw X.vol V fun v => H (X.newC v) + 0) ≤
        ENNReal.ofReal (|(X.lam R (X.val 0 U).2.2 / ((X.val 0 U).1 : ℝ) + t) - X.lam R (X.val 0 V).2.2 / ((X.val 0 V).1 : ℝ)| + ε₀))
    (v : Later p) {U V : Set X.V} {a b : Word m → X.K} (hU : X.Even U a) (hV : X.Even V b) (hUs : U ⊆ X.src v) (hVs : V ⊆ X.tgt v) (hne : U.Nonempty)
    (e : X.val (X.shift v.1 v.2) U = X.val 0 V) {W : Set X.V} (hR : IsClosed R) (hLW : X.LV ∩ R ⊆ W) (hUW : U ⊆ W ∨ Disjoint U W) {t : ℝ}
    (ht : U ⊆ W → t = gap n v.1 v.2.1) (ht' : Disjoint U W → t = 0) :
    ∃ σ, IsSwap U V σ ∧ Carries (X.val (X.shift v.1 v.2)) (X.val 0) U σ ∧
      ∫⁻ y in U, ENNReal.ofReal |(H (X.newC (σ y)) + 0) - (H (X.newC y) + t)| ∂X.vol ≤
        ENNReal.ofReal p.d * X.vol (U ∩ (W \ (X.LV ∩ R))) + X.vol U * ENNReal.ofReal (2 * ε₀) := by
  have hd : Disjoint U V := (X.disjoint_arm v).mono hUs hVs
  have hUV : (X.val 0 U).1 = (X.val 0 V).1 := by rw [← e, (X.val_fst (X.shift v.1 v.2) hU.clopen).1]
  have h0 := X.mass_real_pos hU.clopen hne
  have hVne : V.Nonempty := Charge.nonempty_of_pos (κ := X.val 0) (by rw [← hUV]; exact h0)
  obtain ⟨σ, h1, h2, h3⟩ := lemma18 (vol := X.vol) (fun W hW => X.vol_val _ hW) (fun W hW => X.vol_val 0 hW) hU.clopen hV.clopen hd
    ((X.fillsOn_val (X.shift v.1 v.2)).mono (subset_univ _)) ((X.fillsOn_val 0).mono (subset_univ _)) e hne (h := fun y => H (X.newC y) + t) (h' := fun y => H (X.newC y) + 0)
    ((hH.comp_continuous X.continuous_newC).comp (· + t)) ((hH.comp_continuous X.continuous_newC).comp (· + 0)) hε₀
  have hta : |t| ≤ p.d := by
    rcases hUW with h | h
    · rw [ht h]; exact abs_gap_le _ _
    · rw [ht' h, abs_zero]; exact Nat.cast_nonneg _
  refine ⟨σ, h1, h2, h3.le.trans ?_⟩
  -- the difference of the means
  have hvol : X.vol U = ENNReal.ofReal ((X.val 0 U).1 : ℝ) := X.vol_val 0 hU.clopen
  let D : ℝ := |(X.lam R (X.val 0 U).2.2 / ((X.val 0 U).1 : ℝ) + t) - X.lam R (X.val 0 V).2.2 / ((X.val 0 V).1 : ℝ)|
  have hmL : MeasurableSet (X.LV ∩ R) := (X.isClosed_LV.inter hR).measurableSet
  have hD : ((X.val 0 U).1 : ℝ) * D ≤ p.d * (X.vol (U ∩ (W \ (X.LV ∩ R)))).toReal := by
    have h4 : X.lam R (X.val 0 V).2.2 = _ := X.lam_target R v.1 v.2 hU.clopen hUs e
    have h5 : ((X.val 0 U).1 : ℝ) * D = |t * ((X.val 0 U).1 : ℝ) - gap n v.1 v.2.1 * (X.vol (U ∩ X.LV ∩ R)).toReal| := by
      change ((X.val 0 U).1 : ℝ) * |_| = _
      rw [← hUV, h4, ← abs_of_pos h0, ← abs_mul, abs_of_pos h0]
      congr 1
      field_simp; ring
    rw [h5]
    rcases hUW with h | h
    · -- the source lies in `W`
      have h6 : ((X.val 0 U).1 : ℝ) - (X.vol (U ∩ X.LV ∩ R)).toReal = (X.vol (U ∩ (W \ (X.LV ∩ R)))).toReal := by
        have h7 : X.vol U = X.vol (U ∩ (X.LV ∩ R)) + X.vol (U ∩ (W \ (X.LV ∩ R))) := by
          rw [show U ∩ (W \ (X.LV ∩ R)) = U \ (X.LV ∩ R) from by ext x; exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, h hx.1, hx.2⟩⟩, measure_inter_add_sdiff _ hmL]
        have h8 := congrArg ENNReal.toReal h7
        rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hvol, ENNReal.toReal_ofReal h0.le] at h8
        rw [inter_assoc, h8]; ring
      rw [ht h, ← mul_sub, h6, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_right (abs_gap_le _ _) ENNReal.toReal_nonneg
    · have h6 : U ∩ X.LV ∩ R = ∅ := eq_empty_of_forall_notMem fun x hx => disjoint_left.1 h hx.1.1 (hLW ⟨hx.1.2, hx.2⟩)
      rw [ht' h, h6, measure_empty, ENNReal.toReal_zero, zero_mul, mul_zero, sub_zero, abs_zero]
      exact mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have h4 := hHd U V a b hU hV hne hVne t hta
  calc X.vol U * (qdist (heightLaw X.vol U fun y => H (X.newC y) + t) (heightLaw X.vol V fun y => H (X.newC y) + 0) + ENNReal.ofReal ε₀)
      ≤ X.vol U * (ENNReal.ofReal (D + ε₀) + ENNReal.ofReal ε₀) := by gcongr
    _ = X.vol U * ENNReal.ofReal D + X.vol U * ENNReal.ofReal (2 * ε₀) := by
      have hD0 : 0 ≤ D := abs_nonneg _
      rw [← ENNReal.ofReal_add (by positivity) hε₀.le, ← mul_add, ← ENNReal.ofReal_add hD0 (by positivity)]
      congr 2; ring
    _ ≤ _ := by
      refine add_le_add ?_ le_rfl
      rw [hvol, ← ENNReal.ofReal_mul h0.le]
      refine (ENNReal.ofReal_le_ofReal hD).trans ?_
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_toReal (measure_ne_top _ _)]

end Star

end Paper11
