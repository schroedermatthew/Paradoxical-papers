import Paper4.FourSpace

/-!
# Paper 4: the reference data of row B in dimension four (Section 9.3)

The rotation `refR` turns the first plane by the angle with cosine `-3/5` and sine `4/5` and the second plane by a right angle. It
goes with the vector `refW = (2, -1, 2, -2)`. Linear relations between inner products show that five points in a row of an orbit cannot
all lie on the lower side of `refW`, and that an orbit cannot join two positions of marks in this way. A few inner products with the
vector `refT = (0, -3, 0, 1)` exclude the position of a triple zero.
-/

namespace Paper4

open scoped RealInnerProductSpace

local notation "𝔽" => EuclideanSpace ℝ (Fin 4)

/-- The rotation of row B. -/
noncomputable def refR : 𝔽 ≃ₗᵢ[ℝ] 𝔽 := torus (Real.arccos (-3 / 5)) (Real.pi / 2)

theorem refR_apply (x : 𝔽) :
    refR x = !₂[-3 / 5 * x 0 - 4 / 5 * x 1, 4 / 5 * x 0 + -3 / 5 * x 1, -x 3, x 2] := by
  have h1 : Real.cos (Real.arccos (-3 / 5)) = -3 / 5 := Real.cos_arccos (by norm_num) (by norm_num)
  have h2 : Real.sin (Real.arccos (-3 / 5)) = 4 / 5 := by
    rw [Real.sin_arccos, show (1 : ℝ) - (-3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [refR, torus_apply, h1, h2, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ext i
  fin_cases i <;> simp

/-- The vectors of rows B and C. -/
noncomputable def refW : 𝔽 := !₂[2, -1, 2, -2]

noncomputable def refE4 : 𝔽 := !₂[1, 0, 1, 0]

noncomputable def refD4 : 𝔽 := !₂[0, 1, 0, 3]

theorem inner_refW (x : 𝔽) : ⟪x, refW⟫ = 2 * x 0 - x 1 + 2 * x 2 - 2 * x 3 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp [refW]
  ring

theorem inner_refE4 (x : 𝔽) : ⟪x, refE4⟫ = x 0 + x 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp [refE4]

theorem inner_refD4 (x : 𝔽) : ⟪x, refD4⟫ = x 1 + 3 * x 3 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp [refD4]

/-- The position of a mark in the limit. -/
def AtMark (x : 𝔽) : Prop := ⟪x, refE4⟫ = 0 ∧ ⟪x, refD4⟫ ≤ 0

/-- The position of a triple zero: a positive multiple of `(0, -3, 0, 1)`. -/
def AtTriple (x : 𝔽) : Prop := x 0 = 0 ∧ x 1 = -3 * x 3 ∧ x 2 = 0 ∧ 0 < x 3

theorem eq_zero_of_coords {x : 𝔽} (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0) (h3 : x 3 = 0) : x = 0 := by
  ext i
  fin_cases i
  exacts [h0, h1, h2, h3]

theorem refR_coords {x y : 𝔽} (h : y = refR x) :
    y 0 = -3 / 5 * x 0 - 4 / 5 * x 1 ∧ y 1 = 4 / 5 * x 0 + -3 / 5 * x 1 ∧ y 2 = -x 3 ∧ y 3 = x 2 := by
  rw [h, refR_apply]
  exact ⟨rfl, rfl, rfl, rfl⟩

variable {x : ℕ → 𝔽}

section Relations

/-- **The first relation in (59)**, for five steps from an arbitrary point. -/
theorem relation_five (hx : ∀ i < 5, x (i + 1) = refR (x i)) :
    5 * ⟪x 1, refW⟫ + 6 * ⟪x 2, refW⟫ + 10 * ⟪x 3, refW⟫ + 6 * ⟪x 4, refW⟫ + 5 * ⟪x 5, refW⟫ = 0 := by
  obtain ⟨a0, a1, a2, a3⟩ := refR_coords (hx 0 (by norm_num))
  obtain ⟨b0, b1, b2, b3⟩ := refR_coords (hx 1 (by norm_num))
  obtain ⟨c0, c1, c2, c3⟩ := refR_coords (hx 2 (by norm_num))
  obtain ⟨d0, d1, d2, d3⟩ := refR_coords (hx 3 (by norm_num))
  obtain ⟨e0, e1, e2, e3⟩ := refR_coords (hx 4 (by norm_num))
  simp only [inner_refW]
  norm_num at a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 e0 e1 e2 e3
  linarith

/-- **The relation in (59) for one step.** -/
theorem relation_one (hx : ∀ i < 1, x (i + 1) = refR (x i)) (h0 : ⟪x 0, refE4⟫ = 0) (h1 : ⟪x 1, refE4⟫ = 0) :
    3 * ⟪x 0, refD4⟫ + 3 * ⟪x 1, refD4⟫ + 10 * ⟪x 1, refW⟫ = 0 := by
  obtain ⟨a0, a1, a2, a3⟩ := refR_coords (hx 0 (by norm_num))
  rw [inner_refE4] at h0 h1
  simp only [inner_refW, inner_refD4]
  norm_num at a0 a1 a2 a3
  linarith

/-- **The relation in (59) for two steps.** -/
theorem relation_two (hx : ∀ i < 2, x (i + 1) = refR (x i)) (h0 : ⟪x 0, refE4⟫ = 0) (h1 : ⟪x 2, refE4⟫ = 0) :
    5 * ⟪x 0, refD4⟫ + ⟪x 2, refD4⟫ + 6 * ⟪x 1, refW⟫ = 0 := by
  obtain ⟨a0, a1, a2, a3⟩ := refR_coords (hx 0 (by norm_num))
  obtain ⟨b0, b1, b2, b3⟩ := refR_coords (hx 1 (by norm_num))
  rw [inner_refE4] at h0 h1
  simp only [inner_refW, inner_refD4]
  norm_num at a0 a1 a2 a3 b0 b1 b2 b3
  linarith

/-- **The relation in (59) for three steps.** -/
theorem relation_three (hx : ∀ i < 3, x (i + 1) = refR (x i)) (h0 : ⟪x 0, refE4⟫ = 0) (h1 : ⟪x 3, refE4⟫ = 0) :
    11 * ⟪x 1, refW⟫ + 10 * ⟪x 2, refW⟫ + 11 * ⟪x 3, refW⟫ = 0 := by
  obtain ⟨a0, a1, a2, a3⟩ := refR_coords (hx 0 (by norm_num))
  obtain ⟨b0, b1, b2, b3⟩ := refR_coords (hx 1 (by norm_num))
  obtain ⟨c0, c1, c2, c3⟩ := refR_coords (hx 2 (by norm_num))
  rw [inner_refE4] at h0 h1
  simp only [inner_refW]
  norm_num at a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3
  linarith

/-- **The relation in (59) for four steps.** -/
theorem relation_four (hx : ∀ i < 4, x (i + 1) = refR (x i)) (h0 : ⟪x 0, refE4⟫ = 0) (h1 : ⟪x 4, refE4⟫ = 0) :
    6 * ⟪x 1, refW⟫ + 5 * ⟪x 2, refW⟫ + ⟪x 3, refW⟫ = 0 := by
  obtain ⟨a0, a1, a2, a3⟩ := refR_coords (hx 0 (by norm_num))
  obtain ⟨b0, b1, b2, b3⟩ := refR_coords (hx 1 (by norm_num))
  obtain ⟨c0, c1, c2, c3⟩ := refR_coords (hx 2 (by norm_num))
  obtain ⟨d0, d1, d2, d3⟩ := refR_coords (hx 3 (by norm_num))
  rw [inner_refE4] at h0 h1
  simp only [inner_refW]
  norm_num at a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3
  linarith

end Relations

/-- **Runs of B edges are short.** All terms of the first relation are at most zero. So they vanish, and this gives linear equations
for the first point that have only the solution zero. -/
theorem refR_no_five (hx : ∀ i < 5, x (i + 1) = refR (x i)) (h : ∀ i < 5, ⟪x (i + 1), refW⟫ ≤ 0) : x 0 = 0 := by
  have h0 := relation_five hx
  have h1 := h 0 (by norm_num)
  have h2 := h 1 (by norm_num)
  have h3 := h 2 (by norm_num)
  have h4 := h 3 (by norm_num)
  have h5 := h 4 (by norm_num)
  norm_num at h1 h2 h3 h4 h5
  have v1 : ⟪x 1, refW⟫ = 0 := by linarith
  have v2 : ⟪x 2, refW⟫ = 0 := by linarith
  have v3 : ⟪x 3, refW⟫ = 0 := by linarith
  have v4 : ⟪x 4, refW⟫ = 0 := by linarith
  rw [inner_refW] at v1 v2 v3 v4
  obtain ⟨a0, a1, a2, a3⟩ := refR_coords (hx 0 (by norm_num))
  obtain ⟨b0, b1, b2, b3⟩ := refR_coords (hx 1 (by norm_num))
  obtain ⟨c0, c1, c2, c3⟩ := refR_coords (hx 2 (by norm_num))
  obtain ⟨d0, d1, d2, d3⟩ := refR_coords (hx 3 (by norm_num))
  norm_num at a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3
  exact eq_zero_of_coords (by linarith) (by linarith) (by linarith) (by linarith)

/-- **A run of B edges does not join two positions of marks.** Again all terms of the relation vanish. -/
theorem refR_no_run {l : ℕ} (hl : 1 ≤ l) (hx : ∀ i < l, x (i + 1) = refR (x i)) (h : ∀ i < l, ⟪x (i + 1), refW⟫ ≤ 0)
    (h0 : AtMark (x 0)) (h1 : AtMark (x l)) : x 0 = 0 := by
  by_cases h5 : 5 ≤ l
  · exact refR_no_five (fun i hi => hx i (by omega)) fun i hi => h i (by omega)
  obtain ⟨m1, m2⟩ := h0
  obtain ⟨n1, n2⟩ := h1
  have hl' : l < 5 := by omega
  interval_cases l
  · have h0 := relation_one hx m1 n1
    have h1 := h 0 (by norm_num)
    norm_num at h1
    have v1 : ⟪x 0, refD4⟫ = 0 := by linarith
    have v2 : ⟪x 1, refD4⟫ = 0 := by linarith
    rw [inner_refE4] at m1 n1
    rw [inner_refD4] at v1 v2
    obtain ⟨a0, a1, a2, a3⟩ := refR_coords (hx 0 (by norm_num))
    norm_num at a0 a1 a2 a3
    exact eq_zero_of_coords (by linarith) (by linarith) (by linarith) (by linarith)
  · have h0 := relation_two hx m1 n1
    have h1 := h 0 (by norm_num)
    norm_num at h1
    have v1 : ⟪x 0, refD4⟫ = 0 := by linarith
    have v2 : ⟪x 2, refD4⟫ = 0 := by linarith
    rw [inner_refE4] at m1 n1
    rw [inner_refD4] at v1 v2
    obtain ⟨a0, a1, a2, a3⟩ := refR_coords (hx 0 (by norm_num))
    obtain ⟨b0, b1, b2, b3⟩ := refR_coords (hx 1 (by norm_num))
    norm_num at a0 a1 a2 a3 b0 b1 b2 b3
    exact eq_zero_of_coords (by linarith) (by linarith) (by linarith) (by linarith)
  · have h0 := relation_three hx m1 n1
    have h1 := h 0 (by norm_num)
    have h2 := h 1 (by norm_num)
    have h3 := h 2 (by norm_num)
    norm_num at h1 h2 h3
    have v1 : ⟪x 1, refW⟫ = 0 := by linarith
    have v2 : ⟪x 2, refW⟫ = 0 := by linarith
    rw [inner_refE4] at m1 n1
    rw [inner_refW] at v1 v2
    obtain ⟨a0, a1, a2, a3⟩ := refR_coords (hx 0 (by norm_num))
    obtain ⟨b0, b1, b2, b3⟩ := refR_coords (hx 1 (by norm_num))
    obtain ⟨c0, c1, c2, c3⟩ := refR_coords (hx 2 (by norm_num))
    norm_num at a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3
    exact eq_zero_of_coords (by linarith) (by linarith) (by linarith) (by linarith)
  · have h0 := relation_four hx m1 n1
    have h1 := h 0 (by norm_num)
    have h2 := h 1 (by norm_num)
    have h3 := h 2 (by norm_num)
    norm_num at h1 h2 h3
    have v1 : ⟪x 1, refW⟫ = 0 := by linarith
    have v2 : ⟪x 2, refW⟫ = 0 := by linarith
    rw [inner_refE4] at m1 n1
    rw [inner_refW] at v1 v2
    obtain ⟨a0, a1, a2, a3⟩ := refR_coords (hx 0 (by norm_num))
    obtain ⟨b0, b1, b2, b3⟩ := refR_coords (hx 1 (by norm_num))
    obtain ⟨c0, c1, c2, c3⟩ := refR_coords (hx 2 (by norm_num))
    obtain ⟨d0, d1, d2, d3⟩ := refR_coords (hx 3 (by norm_num))
    norm_num at a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3
    exact eq_zero_of_coords (by linarith) (by linarith) (by linarith) (by linarith)

section Triple

/-- The vector `T`. -/
noncomputable def refT : 𝔽 := !₂[0, -3, 0, 1]

theorem atTriple_iff {y : 𝔽} : AtTriple y ↔ ∃ c : ℝ, 0 < c ∧ y = c • refT := by
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨y 3, h3, ?_⟩
    ext i
    fin_cases i
    · simpa [refT] using h0
    · simpa [refT, mul_comm] using h1
    · simpa [refT] using h2
    · simp [refT]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨by simp [refT], ?_, by simp [refT], by simpa [refT] using hc⟩
    simp [refT, mul_comm]

/-- **The inner products (64).** -/
theorem inner_refT : ⟪refT, refW⟫ = 1 ∧ ⟪refR refT, refW⟫ = 1 := by
  rw [inner_refW, inner_refW, refR_apply]
  norm_num [refT]

/-- No B edge ends at a triple zero. -/
theorem AtTriple.above {y : 𝔽} (h : AtTriple y) : 0 < ⟪y, refW⟫ := by
  obtain ⟨c, hc, rfl⟩ := atTriple_iff.1 h
  rwa [real_inner_smul_left, inner_refT.1, mul_one]

theorem AtTriple.above_next {y : 𝔽} (h : AtTriple y) : 0 < ⟪refR y, refW⟫ := by
  obtain ⟨c, hc, rfl⟩ := atTriple_iff.1 h
  rwa [map_smul, real_inner_smul_left, inner_refT.2, mul_one]

theorem refR_symm_apply (y : 𝔽) :
    refR.symm y = !₂[-3 / 5 * y 0 + 4 / 5 * y 1, -4 / 5 * y 0 - 3 / 5 * y 1, y 3, -y 2] := by
  rw [LinearIsometryEquiv.symm_apply_eq, refR_apply]
  ext i
  fin_cases i <;> simp <;> ring

/-- The five points before `T` in its orbit. -/
theorem refR_symm_refT : refR.symm refT = !₂[-12 / 5, 9 / 5, 1, 0] ∧ refR.symm !₂[-12 / 5, 9 / 5, 1, 0] = !₂[72 / 25, 21 / 25, 0, -1] ∧
    refR.symm !₂[72 / 25, 21 / 25, 0, -1] = !₂[-132 / 125, -351 / 125, -1, 0] ∧
    refR.symm !₂[-132 / 125, -351 / 125, -1, 0] = !₂[-1008 / 625, 1581 / 625, 0, 1] ∧
    refR.symm !₂[-1008 / 625, 1581 / 625, 0, 1] = !₂[9348 / 3125, -711 / 3125, 1, 0] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [refR_symm_apply] <;> ext i <;> fin_cases i <;> norm_num [refT]

/-- **The inner products of `refE4` with the five points before `T`** (Section 9.6). -/
theorem inner_before_refT : ⟪refR.symm^[1] refT, refE4⟫ = -7 / 5 ∧ ⟪refR.symm^[2] refT, refE4⟫ = 72 / 25 ∧
    ⟪refR.symm^[3] refT, refE4⟫ = -257 / 125 ∧ ⟪refR.symm^[4] refT, refE4⟫ = -1008 / 625 ∧
    ⟪refR.symm^[5] refT, refE4⟫ = 12473 / 3125 := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := refR_symm_refT
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, p1, p2, p3, p4, p5, inner_refE4]
  norm_num

/-- The five points before a triple zero in the orbit are not positions of marks. -/
theorem AtTriple.not_atMark {l : ℕ} (hl : 1 ≤ l) (hl' : l ≤ 5) (hx : ∀ i < l, x (i + 1) = refR (x i)) (h : AtTriple (x l)) :
    ¬AtMark (x 0) := by
  obtain ⟨c, hc, h1⟩ := atTriple_iff.1 h
  have h2 : ∀ j ≤ l, x (l - j) = c • refR.symm^[j] refT := by
    intro j
    induction j with
    | zero => exact fun _ => h1
    | succ j ih =>
      intro hj
      have h3 := hx (l - (j + 1)) (by omega)
      rw [show l - (j + 1) + 1 = l - j by omega, ih (by omega)] at h3
      rw [Function.iterate_succ_apply', ← map_smul, h3, LinearIsometryEquiv.symm_apply_apply]
  have h3 := h2 l le_rfl
  rw [Nat.sub_self] at h3
  rintro ⟨m, -⟩
  rw [h3, real_inner_smul_left] at m
  have h4 := (mul_eq_zero.1 m).resolve_left hc.ne'
  obtain ⟨e1, e2, e3, e4, e5⟩ := inner_before_refT
  interval_cases l
  · rw [e1] at h4
    norm_num at h4
  · rw [e2] at h4
    norm_num at h4
  · rw [e3] at h4
    norm_num at h4
  · rw [e4] at h4
    norm_num at h4
  · rw [e5] at h4
    norm_num at h4

end Triple

end Paper4
