import Paper4.Proposition18
import Paper4.Combine

/-!
# Paper 4: after Proposition 18 (covers exist, and two rational balls of different radii)
-/

namespace Paper4

open Metric MeasureTheory Module Set Topology
open scoped ENNReal Function

section Separated

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {R ρ : ℝ}

/-- **Separated points in a ball.** This is the usual comparison of volumes. -/
theorem card_le_of_separated (hR : 0 ≤ R) (hρ : 0 < ρ) (s : Finset E) (hs : ∀ c ∈ s, ‖c‖ ≤ R)
    (h : ∀ c ∈ s, ∀ d ∈ s, c ≠ d → ρ ≤ ‖c - d‖) : (s.card : ℝ) ≤ (1 + 2 * R / ρ) ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have hδ : 0 < ρ / 2 := by positivity
  have hρ' : 0 < R + ρ / 2 := by positivity
  have D : Set.Pairwise (s : Set E) (Disjoint on fun c => ball (c : E) (ρ / 2)) := by
    rintro c hc d hd hcd
    apply ball_disjoint_ball
    rw [dist_eq_norm, add_halves]
    exact h c hc d hd hcd
  have hsub : (⋃ c ∈ s, ball (c : E) (ρ / 2)) ⊆ ball (0 : E) (R + ρ / 2) := by
    refine iUnion₂_subset fun x hx => ball_subset_ball' ?_
    rw [dist_zero_right]
    linarith [hs x hx]
  have I : (s.card : ℝ≥0∞) * ENNReal.ofReal ((ρ / 2) ^ finrank ℝ E) * μ (ball 0 1) ≤
      ENNReal.ofReal ((R + ρ / 2) ^ finrank ℝ E) * μ (ball 0 1) :=
    calc (s.card : ℝ≥0∞) * ENNReal.ofReal ((ρ / 2) ^ finrank ℝ E) * μ (ball 0 1) = μ (⋃ c ∈ s, ball (c : E) (ρ / 2)) := by
          rw [measure_biUnion_finset D fun c _ => measurableSet_ball]
          simp only [μ.addHaar_ball_of_pos _ hδ, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ μ (ball (0 : E) (R + ρ / 2)) := measure_mono hsub
      _ = _ := by simp only [μ.addHaar_ball_of_pos _ hρ']
  have J : (s.card : ℝ≥0∞) * ENNReal.ofReal ((ρ / 2) ^ finrank ℝ E) ≤ ENNReal.ofReal ((R + ρ / 2) ^ finrank ℝ E) :=
    (ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne).1 I
  have K : (s.card : ℝ) * (ρ / 2) ^ finrank ℝ E ≤ (R + ρ / 2) ^ finrank ℝ E := by
    have h1 := ENNReal.toReal_le_of_le_ofReal (pow_nonneg hρ'.le _) J
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at h1
  have h2 : 1 + 2 * R / ρ = (R + ρ / 2) / (ρ / 2) := by
    field_simp
    ring
  rw [h2, div_pow, le_div_iff₀ (by positivity)]
  exact K

/-- **Covers by balls of radius `ρ`.** The centers form a maximal separated set. -/
theorem exists_cover (hR : 0 ≤ R) (hρ : 0 < ρ) : ∃ s : Finset E, (s.card : ℝ) ≤ (1 + 2 * R / ρ) ^ finrank ℝ E ∧
    ∀ x : E, ‖x‖ ≤ R → ∃ c ∈ s, ‖x - c‖ < ρ := by
  classical
  let Sep : Finset E → Prop := fun s => (∀ c ∈ s, ‖c‖ ≤ R) ∧ ∀ c ∈ s, ∀ d ∈ s, c ≠ d → ρ ≤ ‖c - d‖
  by_contra hno
  push Not at hno
  have hstep : ∀ k : ℕ, ∃ s, Sep s ∧ s.card = k := by
    intro k
    induction k with
    | zero => exact ⟨∅, ⟨fun c hc => absurd hc (Finset.notMem_empty c), fun c hc => absurd hc (Finset.notMem_empty c)⟩, rfl⟩
    | succ k ih =>
      obtain ⟨s, hs, hk⟩ := ih
      obtain ⟨x, hx, hxs⟩ := hno s (card_le_of_separated hR hρ s hs.1 hs.2)
      have hxs' : x ∉ s := fun h => by
        have h1 := hxs x h
        rw [sub_self, norm_zero] at h1
        linarith
      refine ⟨insert x s, ⟨fun c hc => ?_, fun c hc d hd hcd => ?_⟩, by rw [Finset.card_insert_of_notMem hxs', hk]⟩
      · rcases Finset.mem_insert.1 hc with rfl | hc
        · exact hx
        · exact hs.1 c hc
      · rcases Finset.mem_insert.1 hc with h1 | h1 <;> rcases Finset.mem_insert.1 hd with h2 | h2
        · exact absurd (h1.trans h2.symm) hcd
        · rw [h1]
          exact hxs d h2
        · rw [h2, norm_sub_rev]
          exact hxs c h1
        · exact hs.2 c h1 d h2 hcd
  obtain ⟨k, hk⟩ := exists_nat_gt ((1 + 2 * R / ρ) ^ finrank ℝ E)
  obtain ⟨s, hs, hsk⟩ := hstep k
  have h1 := card_le_of_separated hR hρ s hs.1 hs.2
  rw [hsk] at h1
  linarith

end Separated

variable {n : ℕ}

/-- **Rational centers.** A ball of radius `R` is covered by at most `(1 + 2 R / r) ^ n` balls of radius `r` with rational
centers. -/
theorem exists_rational_cover {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r) : ∃ (M : ℕ) (c : Fin M → EuclideanSpace ℝ (Fin n)),
    (M : ℝ) ≤ (1 + 2 * R / r) ^ n ∧ (∀ j, c j ∈ ratPoints (Fin n)) ∧
      ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ R → ∃ j, ‖x - c j‖ < r := by
  classical
  -- a slightly smaller radius with the same integral bound
  set L := ⌊(1 + 2 * R / r) ^ n⌋₊ with hL
  have h1 : (1 + 2 * R / r) ^ n < L + 1 := Nat.lt_floor_add_one _
  have hcont : ContinuousAt (fun ρ : ℝ => (1 + 2 * R / ρ) ^ n) r := by
    have hr' : r ≠ 0 := hr.ne'
    fun_prop (disch := exact hr')
  have h2 : ∀ᶠ ρ in 𝓝 r, (1 + 2 * R / ρ) ^ n < L + 1 := hcont.eventually_lt continuousAt_const h1
  have h3 : ∀ᶠ ρ in 𝓝[<] r, 0 < ρ := (lt_mem_nhds hr).filter_mono nhdsWithin_le_nhds
  obtain ⟨ρ, ⟨hρ1, hρ2⟩, hρr⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and h3 |>.and self_mem_nhdsWithin).exists
  have hρr' : ρ < r := hρr
  obtain ⟨s, hs, hcov⟩ := exists_cover (E := EuclideanSpace ℝ (Fin n)) hR hρ2
  rw [finrank_euclideanSpace_fin] at hs
  have hsL : s.card ≤ L := by
    have h4 : (s.card : ℝ) < (L + 1 : ℕ) := by
      push_cast
      exact hs.trans_lt hρ1
    exact Nat.lt_succ_iff.1 (by exact_mod_cast h4)
  -- move the centers
  have hmove : ∀ c : EuclideanSpace ℝ (Fin n), ∃ c' ∈ ratPoints (Fin n), ‖c' - c‖ < r - ρ := fun c => by
    obtain ⟨c', hc', hq⟩ := exists_ratPoint (isOpen_ball (x := c) (ε := r - ρ)) ⟨c, mem_ball_self (sub_pos.2 hρr')⟩
    exact ⟨c', hq, mem_ball_iff_norm.1 hc'⟩
  choose f hf hf' using hmove
  let e : Fin s.card ≃ s := s.equivFin.symm
  refine ⟨s.card, fun j => f (e j), ?_, fun j => hf _, fun x hx => ?_⟩
  · calc (s.card : ℝ) ≤ L := by exact_mod_cast hsL
      _ ≤ _ := Nat.floor_le (by positivity)
  · obtain ⟨c, hc, hxc⟩ := hcov x hx
    refine ⟨e.symm ⟨c, hc⟩, ?_⟩
    change ‖x - f (e (e.symm ⟨c, hc⟩))‖ < r
    rw [Equiv.apply_symm_apply]
    calc ‖x - f c‖ = ‖(x - c) - (f c - c)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖x - c‖ + ‖f c - c‖ := norm_sub_le _ _
      _ < ρ + (r - ρ) := add_lt_add hxc (hf' c)
      _ = r := by ring

/-- The rational points of the open ball with center `c` and radius `r`. -/
def ratBallAt (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) : Set (ratPoints (Fin n)) :=
  {x | ‖(x : EuclideanSpace ℝ (Fin n)) - c‖ < r}

theorem isClopen_ratBallAt {c : EuclideanSpace ℝ (Fin n)} (hc : c ∈ ratPoints (Fin n)) {r : ℝ}
    (h : ∀ x ∈ ratPoints (Fin n), ‖x‖ ≠ r) : IsClopen (ratBallAt c r) := by
  let f : ratPoints (Fin n) → ratPoints (Fin n) := fun x => ⟨x.1 - c, ratPoints_sub x.2 hc⟩
  have hf : Continuous f := (continuous_subtypeVal.sub continuous_const).subtype_mk _
  have h1 := (isClopen_trace_sphere h).preimage hf
  have h2 : ratBallAt c r = f ⁻¹' {x : ratPoints (Fin n) | ‖(x : EuclideanSpace ℝ (Fin n))‖ < r} := rfl
  rw [h2]
  exact h1

theorem shift_inv_coe {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ ratPoints (Fin n)) (x : ratPoints (Fin n)) :
    (((RotationData.Rational.shift hv)⁻¹ • x : ratPoints (Fin n)) : EuclideanSpace ℝ (Fin n)) = x - v := by
  rw [ratAction_coe, RotationData.Rational.shift_inv_smul]

/-- **Every nonempty clopen set of rational points contains a rational ball.** -/
theorem exists_ball_subset {P : Set (ratPoints (Fin n))} (hP : IsOpen P) (hne : P.Nonempty) :
    ∃ c ∈ ratPoints (Fin n), ∃ r > 0, ∀ x : ratPoints (Fin n), ‖(x : EuclideanSpace ℝ (Fin n)) - c‖ < r → x ∈ P := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hP p hp
  refine ⟨p, p.2, r, hr, fun x hx => hsub ?_⟩
  rw [mem_ball, Subtype.dist_eq, dist_eq_norm]
  exact hx

/-- **Covers by compactness.** Finitely many translates of a ball, by rational vectors, cover a bounded set of rational points. For they
cover the closure of this set in the real space, and it is compact. -/
theorem exists_translates_cover {P : Set (ratPoints (Fin n))} {R : ℝ} (hPb : ∀ x ∈ P, ‖(x : EuclideanSpace ℝ (Fin n))‖ ≤ R)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) : ∃ (M : ℕ) (h : Fin M → ratMotions n),
      ∀ x ∈ P, ∃ j, ‖(((h j)⁻¹ • x : ratPoints (Fin n)) : EuclideanSpace ℝ (Fin n)) - c‖ < r := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := closure ((↑) '' P)
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded isClosed_closure (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (r := R)
      |>.subset (closure_minimal ?_ isClosed_closedBall))
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact hPb x hx
  -- the translates of the open real ball by rational vectors cover the space
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun v : ratPoints (Fin n) => ball (c + v) r) (fun _ => isOpen_ball) fun x _ => by
    obtain ⟨v, hv, hvq⟩ := exists_ratPoint (isOpen_ball (x := x - c) (ε := r)) ⟨x - c, mem_ball_self hr⟩
    refine mem_iUnion.2 ⟨⟨v, hvq⟩, ?_⟩
    rw [mem_ball_iff_norm] at hv ⊢
    have e : x - (c + v) = -(v - (x - c)) := by abel
    rw [e, norm_neg]
    exact hv
  refine ⟨t.card, fun j => RotationData.Rational.shift (t.equivFin.symm j).1.2, fun x hx => ?_⟩
  obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.1 (ht (subset_closure ⟨x, hx, rfl⟩))
  refine ⟨t.equivFin ⟨v, hv⟩, ?_⟩
  rw [shift_inv_coe, Equiv.symm_apply_apply]
  rw [mem_ball_iff_norm] at hxv
  have e : (x : EuclideanSpace ℝ (Fin n)) - v - c = x - (c + v) := by abel
  rwa [e]

/-- **The assumptions of Proposition 18 always hold**: any two nonempty bounded clopen sets of rational points are
equidecomposable with finitely many clopen pieces. -/
theorem exists_equidecomposable (hn : 3 ≤ n) {P Q : Set (ratPoints (Fin n))} (hP : IsClopen P) (hQ : IsClopen Q)
    (hP0 : P.Nonempty) (hQ0 : Q.Nonempty) {R : ℝ} (hPb : ∀ x ∈ P, ‖(x : EuclideanSpace ℝ (Fin n))‖ ≤ R)
    (hQb : ∀ x ∈ Q, ‖(x : EuclideanSpace ℝ (Fin n))‖ ≤ R) : ∃ N, Equidecomposable (ratMotions n) IsClopen P Q N := by
  obtain ⟨c, hc, r, hr, hcr⟩ := exists_ball_subset hQ.isOpen hQ0
  obtain ⟨c', hc', r', hr', hcr'⟩ := exists_ball_subset hP.isOpen hP0
  obtain ⟨M, h, hcov⟩ := exists_translates_cover hPb c hr
  obtain ⟨M', h', hcov'⟩ := exists_translates_cover hQb c' hr'
  exact ⟨_, proposition18 hn hP hQ hc hc' hr hr' hcr hcr' h hcov h' hcov'⟩

/-- **Two rational balls, upper bound.** For `n ≥ 3`, clopen rational balls of radii `R ≥ r > 0` are equidecomposable
under `G_n` with at most `4 · 3 ^ n (R / r) ^ n + 4` clopen pieces. -/
theorem ball_equidecomposable (hn : 3 ≤ n) {c c' : EuclideanSpace ℝ (Fin n)} (hc : c ∈ ratPoints (Fin n))
    (hc' : c' ∈ ratPoints (Fin n)) {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hR : IsClopen (ratBallAt c R))
    (hr' : IsClopen (ratBallAt c' r)) :
    ∃ N : ℕ, (N : ℝ) ≤ 4 * 3 ^ n * (R / r) ^ n + 4 ∧
      Equidecomposable (ratMotions n) IsClopen (ratBallAt c R) (ratBallAt c' r) N := by
  have hR0 : 0 < R := hr.trans_le hrR
  obtain ⟨M, a, hM, ha, hcov⟩ := exists_rational_cover (n := n) hR0.le hr
  refine ⟨4 * (M + 1), ?_, proposition18 hn hR hr' hc' hc hr hR0
    (fun x hx => hx) (fun x hx => hx) (fun j => RotationData.Rational.shift (ratPoints_sub (ratPoints_add hc (ha j)) hc'))
    (fun x hx => ?_) (fun _ => RotationData.Rational.shift (ratPoints_sub hc' hc)) fun x hx => ⟨0, ?_⟩⟩
  · have h1 : 1 ≤ R / r := by rwa [one_le_div hr]
    have h2 : 1 + 2 * R / r ≤ 3 * (R / r) := by
      rw [mul_div_assoc]
      linarith
    have h3 : (1 + 2 * R / r) ^ n ≤ 3 ^ n * (R / r) ^ n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h2 n
    push_cast
    linarith
  · obtain ⟨j, hj⟩ := hcov (x - c) (le_of_lt hx)
    refine ⟨j, ?_⟩
    rw [shift_inv_coe]
    have e : (x : EuclideanSpace ℝ (Fin n)) - (c + a j - c') - c' = x - c - a j := by abel
    rwa [e]
  · rw [shift_inv_coe]
    have e : (x : EuclideanSpace ℝ (Fin n)) - (c' - c) - c = x - c' := by abel
    rw [e]
    exact lt_of_lt_of_le hx hrR

/-- **Two rational balls, lower bound.** Equidecomposition under `G_n` requires at least `(R / r) ^ n` pieces of any kind. -/
theorem le_of_ball_equidecomposable {good : Set (ratPoints (Fin n)) → Prop} {c c' : EuclideanSpace ℝ (Fin n)} {R r : ℝ}
    (hR : 0 < R) (hr : 0 < r) {N : ℕ}
    (h : Equidecomposable (ratMotions n) good (ratBallAt c R) (ratBallAt c' r) N) : (R / r) ^ n ≤ N := by
  obtain ⟨s, A, hA, -⟩ := h
  let E := EuclideanSpace ℝ (Fin n)
  -- the larger ball is covered by images of the smaller one
  have h1 : ball c R ⊆ ⋃ i, (s i).1.symm '' closedBall c' r := by
    have h2 : IsClosed (⋃ i, (s i).1.symm '' closedBall c' r) :=
      isClosed_iUnion_of_finite fun i => (s i).1.symm.toHomeomorph.isClosedMap _ isClosed_closedBall
    intro x hx
    have h3 : closure (ball c R ∩ ratPoints (Fin n)) ⊆ ⋃ i, (s i).1.symm '' closedBall c' r := by
      refine h2.closure_subset_iff.2 ?_
      rintro y ⟨hy, hyq⟩
      obtain ⟨i, hi, -⟩ := hA.source ⟨y, hyq⟩ (mem_ball_iff_norm.1 hy)
      have h4 := hA.maps i _ hi
      refine mem_iUnion.2 ⟨i, (s i).1 y, ?_, (s i).1.symm_apply_apply y⟩
      exact mem_closedBall_iff_norm.2 (le_of_lt h4)
    refine h3 (mem_closure_iff.2 fun O hO hxO => ?_)
    obtain ⟨y, ⟨hy, hy'⟩, hyq⟩ := exists_ratPoint (hO.inter isOpen_ball) ⟨x, hxO, hx⟩
    exact ⟨y, hy, hy', hyq⟩
  have h2 : volume (ball c R) ≤ N * volume (closedBall c' r) := by
    calc volume (ball c R) ≤ volume (⋃ i, (s i).1.symm '' closedBall c' r) := measure_mono h1
      _ ≤ ∑ i, volume ((s i).1.symm '' closedBall c' r) := measure_iUnion_fintype_le _ _
      _ = N * volume (closedBall c' r) := by
        have h3 : ∀ i, volume ((s i).1.symm '' closedBall c' r) = volume (closedBall c' r) := fun i => by
          rw [IsometryEquiv.image_closedBall, Measure.addHaar_closedBall_center, Measure.addHaar_closedBall_center volume c']
        simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Measure.addHaar_ball_of_pos _ _ hR, Measure.addHaar_closedBall _ _ hr.le, finrank_euclideanSpace_fin, ← mul_assoc] at h2
  have h3 := (ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne).1 h2
  have h4 : R ^ n ≤ N * r ^ n := by
    have h5 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) ENNReal.ofReal_ne_top) h3
    rwa [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity)] at h5
  rw [div_pow, div_le_iff₀ (by positivity)]
  exact h4

end Paper4
