import Paper10.SparseEdges

/-!
# Paper 10: the indicator function of a sparse matching is not a sum of the values at the ends (proof of Proposition 12)

Suppose that `1_M = B* p` for the selected edges `M`. At one end of every selected edge `|p| ≥ 1 / 2`. By `many_points` there are at least
`r + 1` points with `|p| ≥ 1 / 2` near this edge, and by mass transport the square of the norm of `p` is at least `(r + 1) μ(I) / 4`. The
bound for the signless Laplacian gives at most `μ(I) / γ`. This is impossible for `r > 4 / γ`.
-/

namespace Paper10

open MeasureTheory Set Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {R : MPRel μ} [MeasurableEq X] {G : SimpleGraph X} {d r : ℕ} {I : Set X}
  {w : X → X}

/-- An equation for almost every edge holds for all edges of almost every component. -/
theorem ae_edges [IsFiniteMeasure μ] (hG : R.IsGraph G) (hreg : ∀ x, deg G x = d) {P : X × X → Prop} (h : ∀ᵐ e ∂edgeMeasure hG, P e) :
    ∀ᵐ x ∂μ, ∀ y, R.r x y → ∀ z, G.Adj y z → P (y, z) := by
  have := isFiniteKernel_nb hG fun x => (hreg x).le
  refine R.ae_class ?_
  rw [edgeMeasure] at h
  filter_upwards [Measure.ae_ae_of_ae_compProd h] with x hx z hz
  rw [nbKernel_apply, ae_restrict_iff' (hG.finite x).measurableSet, ae_iff, Measure.count_eq_zero_iff] at hx
  by_contra h1
  exact notMem_empty z (hx ▸ fun h2 => h1 (h2 hz))

omit [MeasurableSpace X] [MeasurableEq X] in
/-- Near every selected edge there are at least `r + 1` points with `|p| ≥ 1 / 2`. -/
theorem many_half_points (hfin : ∀ x, (G.neighborSet x).Finite) (hreg : ∀ x, deg G x = d) (hd : 2 ≤ d)
    (hsparse : ∀ x ∈ I, ∀ y ∈ I, y ∈ ball G (2 * r + 3) x → x = y) (hw : ∀ x, G.Adj x (w x)) {p : X → ℝ} {x : X} (hx : x ∈ I)
    (hinf : {y | G.Reachable x y}.Infinite) (hp : ∀ y, G.Reachable x y → ∀ z, G.Adj y z → selInd I w (y, z) = p y + p z) :
    r + 1 ≤ {u | u ∈ ball G (r + 1) x ∧ 1 / 2 ≤ |p u|}.ncard := by
  classical
  have hsymm : ∀ u v, Selected I w u v → Selected I w v u := fun u v h => h.symm
  have hsel : Selected I w x (w x) := .inl ⟨hx, rfl⟩
  have hfinite : {u | u ∈ ball G (r + 1) x ∧ 1 / 2 ≤ |p u|}.Finite := (finite_ball hfin).subset fun u hu => hu.1
  -- the sum of the values at the two ends of the selected edge is one
  have h1 : p x + p (w x) = 1 := by rw [← hp x (SimpleGraph.Reachable.refl x) _ (hw x), selInd, ite_eq_left hsel]
  have h2 : ∀ u v, G.Reachable x u → G.Adj u v → ¬Selected I w u v → p u + p v = 0 := fun u v hu e h => by
    rw [← hp u hu v e, selInd, ite_eq_right h]
  have h3 : 1 / 2 ≤ |p x| ∨ 1 / 2 ≤ |p (w x)| := by
    by_contra! h
    linarith [le_abs_self (p x), le_abs_self (p (w x))]
  rcases h3 with h3 | h3
  · have h4 := many_points (r := r) (z := x) (z' := w x) hfin hreg hd hsymm (hw x) hinf h2
      (fun h => by rw [h, abs_zero] at h3; norm_num at h3) (by
        rintro u hu v (⟨hu', rfl⟩ | ⟨hv, rfl⟩)
        · obtain rfl := hsparse x hx u hu' (ball_mono (by omega) hu); exact .inl ⟨rfl, rfl⟩
        · obtain rfl := hsparse x hx v hv (ball_mono (by omega) (ball_trans hu (mem_ball_one (hw v).symm))); exact .inr ⟨rfl, rfl⟩)
    refine h4.trans (ncard_le_ncard (fun u hu => ⟨ball_mono (Nat.le_succ r) hu.1, ?_⟩) hfinite)
    rw [hu.2]; exact h3
  · have hb : ∀ {n u}, u ∈ ball G n (w x) → u ∈ ball G (1 + n) x := fun hu => ball_trans (mem_ball_one (hw x)) hu
    have hreach : ∀ {y}, G.Reachable (w x) y ↔ G.Reachable x y :=
      ⟨fun h => (hw x).reachable.trans h, fun h => (hw x).symm.reachable.trans h⟩
    have h4 := many_points (r := r) (z := w x) (z' := x) hfin hreg hd hsymm (hw x).symm (by simpa only [hreach] using hinf)
      (fun u v hu => h2 u v (hreach.1 hu)) (fun h => by rw [h, abs_zero] at h3; norm_num at h3) (by
        rintro u hu v (⟨hu', rfl⟩ | ⟨hv, rfl⟩)
        · obtain rfl := hsparse x hx u hu' (ball_mono (by omega) (hb hu)); exact .inr ⟨rfl, rfl⟩
        · obtain rfl := hsparse x hx v hv (ball_mono (by omega) (ball_trans (hb hu) (mem_ball_one (hw v).symm))); exact .inl ⟨rfl, rfl⟩)
    refine h4.trans (ncard_le_ncard (fun u hu => ⟨by rw [Nat.add_comm]; exact hb hu.1, ?_⟩) hfinite)
    rw [hu.2]; exact h3

/-- **The indicator function of the selected edges is not of the form `B* p`.** -/
theorem selected_ne_endSum [IsProbabilityMeasure μ] (hG : R.IsGraph G) (hreg : ∀ x, deg G x = d) (hd : 2 ≤ d)
    (hinf : ∀ᵐ x ∂μ, {y | G.Reachable x y}.Infinite) {γ : ℝ} (hγ : 0 < γ)
    (hbound : ∀ p : X → ℝ, MemLp p 2 μ → γ * ∫ x, p x ^ 2 ∂μ ≤ (∫ e, endSum p e ^ 2 ∂edgeMeasure hG) / 2) (hr : 4 / γ < r)
    (hI : MeasurableSet I) (hsparse : ∀ x ∈ I, ∀ y ∈ I, y ∈ ball G (2 * r + 3) x → x = y) (hpos : 0 < μ I) (hwm : Measurable w)
    (hw : ∀ x, G.Adj x (w x)) {p : X → ℝ} (hp : MemLp p 2 μ) : ¬selInd I w =ᵐ[edgeMeasure hG] endSum p := by
  intro heq
  -- a measurable representative
  obtain ⟨q, hq, hpq⟩ := hp.aestronglyMeasurable
  have hqL : MemLp q 2 μ := hp.ae_eq hpq
  have heq' : selInd I w =ᵐ[edgeMeasure hG] endSum q := heq.trans (endSum_congr hG hreg hpq)
  have hqm := hq.measurable
  -- the points outside a null set
  obtain ⟨Z, hZ, hZ0, -, hgood⟩ := R.exists_null ((ae_edges hG hreg heq').and hinf)
  let A := I \ Z
  have hA : MeasurableSet A := hI.diff hZ
  have hAI : μ A = μ I := measure_sdiff_null hZ0
  let B : Set X := {u | 1 / 2 ≤ |q u|}
  have hB : MeasurableSet B := measurableSet_le measurable_const (continuous_abs.measurable.comp hqm)
  have h1 : ((r + 1 : ℕ) : ℝ≥0∞) * μ A ≤ 1 * μ B := by
    refine R.mul_measure_le (S := fun x u => u ∈ ball G (r + 1) x) (measurable_ball hG) (fun x u h => rel_of_mem_ball hG h) hA hB ?_ ?_
    · rintro x ⟨hxI, hxZ⟩
      obtain ⟨h2, h3⟩ := hgood x hxZ
      have h4 := many_half_points hG.finite hreg hd hsparse hw hxI h3 fun y hy z e => h2 y (hG.reachable hy) z e
      have h5 : {u | u ∈ ball G (r + 1) x ∧ u ∈ B}.Finite := (finite_ball hG.finite).subset fun u hu => hu.1
      rw [← h5.cast_ncard_eq]
      exact_mod_cast h4
    · intro u _
      have h2 : {x | u ∈ ball G (r + 1) x ∧ x ∈ A}.encard ≤ 1 := by
        rw [encard_le_one_iff]
        rintro x x' ⟨h3, h4⟩ ⟨h5, h6⟩
        exact hsparse x h4.1 x' h6.1 (ball_mono (by omega) (ball_trans h3 (ball_symm h5)))
      exact_mod_cast ENat.toENNReal_le.2 h2
  rw [hAI, one_mul] at h1
  have h2 : ((r + 1 : ℕ) : ℝ) * μ.real I ≤ μ.real B := by
    have := ENNReal.toReal_mono (measure_ne_top μ B) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
  -- the norm of `q`
  have h3 : 1 / 4 * μ.real B ≤ ∫ x, q x ^ 2 ∂μ := by
    have h4 : ∫ x, B.indicator (fun _ => (1 / 4 : ℝ)) x ∂μ = 1 / 4 * μ.real B := by
      rw [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_comm]
    rw [← h4]
    refine integral_mono ((integrable_const _).indicator hB) hqL.integrable_sq fun x => ?_
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx, ← sq_abs]
      have h5 : (1 : ℝ) / 2 ≤ |q x| := hx
      nlinarith
    · rw [indicator_of_notMem hx]; exact sq_nonneg _
  have h4 := hbound q hqL
  have h5 : ∫ e, endSum q e ^ 2 ∂edgeMeasure hG = ∫ e, selInd I w e ^ 2 ∂edgeMeasure hG :=
    integral_congr_ae (by filter_upwards [heq'] with e he; rw [he])
  have h6 := integral_selInd_le hG hreg hI hwm
  rw [h5] at h4
  have h7 : 0 < μ.real I := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have h8 : γ * (((r + 1 : ℕ) : ℝ) * μ.real I / 4) ≤ μ.real I := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hγ.le) (h4.trans h6)
    linarith
  rw [div_lt_iff₀ hγ] at hr
  push_cast at h8
  nlinarith [mul_pos hγ h7]

end Paper10
