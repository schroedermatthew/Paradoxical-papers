import Paper4.CapGeometry

/-!
# Paper 4: the hypotheses of the count hold for small translations (statements (14) to (22))
-/

namespace Paper4

open FreeGroup
open scoped RealInnerProductSpace

/-- A rough form of the norm. Here `a₀` and `a₁` are the distances of the centers of two of the small balls from
zero. -/
noncomputable def level {V : Type*} [Norm V] (ρ r a₀ a₁ : ℝ) (x : V) : ℕ :=
  if ‖x‖ < ρ then 0 else if r / 2 < ‖x‖ then 1 else if |‖x‖ - a₀| < ρ then 2 else if |‖x‖ - a₁| < ρ then 3 else 4

namespace RotationData

variable {V J : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {S : RotationData V}

/-- The numerical conditions. The numbers `κ`, `ε` and `δ` depend only on the rotations and on the finite set of short
words. Then `l` is chosen small, and finally `ρ` is chosen small. -/
structure Small (S : RotationData V) (w : Rot J →* FreeGroup Bool) (L : ℕ) (κ ε δ r l A D ρ : ℝ) : Prop where
  L_pos : 1 ≤ L
  κ_pos : 0 < κ
  good : ∀ y, ∃ i < L, κ * ‖S.b y - y‖ ≤ ⟪(S.b ^ i) y, S.v⟫
  ε_pos : 0 < ε
  far : ∀ g ∈ words J (200 * L + 6), w g ∉ Subgroup.zpowers (of true) →
    ∀ y, ε * ‖y‖ ≤ ‖S.b y - y‖ + ‖S.b (S.rot (w g) y) - S.rot (w g) y‖
  far_τ : ∀ y, ε * ‖y‖ ≤ ‖S.b y - y‖ + ‖S.b (S.τ y) - S.τ y‖
  far_conj : ∀ i : ℕ, 0 < i → i < 100 * L → ∀ y, ε * ‖y‖ ≤ ‖S.b y - y‖ +
    ‖S.b (S.τ.symm ((S.b ^ i) (S.τ y))) - S.τ.symm ((S.b ^ i) (S.τ y))‖
  δ_pos : 0 < δ
  sep₀ : ∀ g ∈ words J (200 * L + 6), g ≠ 1 → δ ≤ ‖S.rot (w g) S.z₀ - S.z₀‖
  sep₁ : ∀ g ∈ words J (200 * L + 6), g ≠ 1 → δ ≤ ‖S.rot (w g) S.z₁ - S.z₁‖
  sep₂ : ∀ g ∈ words J (200 * L + 6), g ≠ 1 → δ ≤ ‖S.rot (w g) S.z₂ - S.z₂‖
  norm₀ : δ ≤ ‖S.z₀‖
  norm₁ : δ ≤ ‖S.z₁‖
  norm₂ : δ ≤ ‖S.z₂‖
  diff₁ : δ ≤ |‖S.z₁‖ - ‖S.z₀‖|
  diff₂ : δ ≤ |‖S.z₂‖ - ‖S.z₀‖|
  diff₃ : δ ≤ |‖S.z₂‖ - ‖S.z₁‖|
  norm_v : δ ≤ ‖S.v‖
  v_move : ∀ i : ℕ, 0 < i → i < 100 * L → δ ≤ ‖(S.b ^ i) S.v - S.v‖
  r_pos : 0 < r
  l_pos : 0 < l
  A_pos : 0 < A
  ρ_pos : 0 < ρ
  p₁ : 2 * A + 4 * l * ‖S.v‖ < ε * (r / 2)
  p₂ : D < 2 * (l * ‖S.v‖) ^ 2
  centers : ‖l • S.v‖ < r / 4 ∧ ‖l • S.z₀‖ < r / 4 ∧ ‖l • S.z₁‖ < r / 4 ∧ ‖l • S.z₂‖ < r / 4
  p₃ : 2 * ρ ≤ l * δ
  p₄ : l * ‖S.z₀‖ + ρ ≤ r / 2
  p₅ : l * ‖S.z₁‖ + ρ ≤ r / 2
  p₆ : l * ‖S.z₂‖ + ρ ≤ r / 2
  p₇ : ρ + l * ‖S.v‖ ≤ r / 2
  p₈ : l ^ 2 * ‖S.v‖ ^ 2 < D
  p₉ : l * ‖S.v‖ ^ 2 < 2 * κ * A

namespace Small

variable {w : Rot J →* FreeGroup Bool} {L : ℕ} {κ ε δ r l A D ρ : ℝ} (h : Small S w L κ ε δ r l A D ρ) {U : Set V}

include h

/-- **Statement (19).** Both the cap and its image under the translated motion are outside the ball of radius `r / 2`. -/
theorem cap_norms {x : V} (hx : x ∈ S.cap U r A D) : r / 2 < ‖x‖ ∧ r / 2 < ‖S.motion l x‖ := by
  have hv := h.centers.1
  have hD := h.p₂
  rw [← Real.norm_of_nonneg h.l_pos.le, ← norm_smul] at hD
  have h1 : 3 * r / 4 < ‖x‖ := by
    have h2 := pow_lt_pow_left₀ hv (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)
    nlinarith [hx.2.2, norm_nonneg x, h.r_pos]
  have h2 := norm_sub_le (S.τ x + l • S.v) (l • S.v)
  rw [add_sub_cancel_right, LinearIsometryEquiv.norm_map] at h2
  rw [motion_apply]
  constructor <;> linarith [h.r_pos]

theorem lt_norm_of_cap {x : V} (hx : x ∈ S.cap U r A D) : r / 2 < ‖x‖ := (h.cap_norms hx).1

/-- The norm bound in (22). -/
theorem motion_ball_lt {x : V} (hx : ‖x‖ < ρ) : ‖S.motion l x‖ < r / 2 := by
  rw [motion_apply]
  refine (norm_add_le _ _).trans_lt ?_
  rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_of_nonneg h.l_pos.le]
  exact (add_lt_add_left hx _).trans_le h.p₇

theorem ρ_le : ρ ≤ r / 2 := by
  have h1 := h.p₇
  have h2 := h.l_pos
  have h3 : 0 ≤ l * ‖S.v‖ := by positivity
  linarith

theorem abs_sub_lt {x z : V} (hx : ‖x - l • z‖ < ρ) : |‖x‖ - l * ‖z‖| < ρ := by
  have h1 := abs_norm_sub_norm_le x (l • z)
  rw [norm_smul, Real.norm_of_nonneg h.l_pos.le] at h1
  exact h1.trans_lt hx

theorem level_C {x : V} (hx : ‖x‖ < ρ) : level ρ r (l * ‖S.z₀‖) (l * ‖S.z₁‖) x = 0 := if_pos hx

theorem level_R {x : V} (hx : x ∈ S.cap U r A D) : level ρ r (l * ‖S.z₀‖) (l * ‖S.z₁‖) x = 1 := by
  have h1 := h.lt_norm_of_cap hx
  have h2 := h.ρ_le
  rw [level, if_neg (by linarith), if_pos h1]

theorem level_0 {x : V} (hx : ‖x - l • S.z₀‖ < ρ) : level ρ r (l * ‖S.z₀‖) (l * ‖S.z₁‖) x = 2 := by
  have h1 := h.abs_sub_lt hx
  have h2 := abs_lt.1 h1
  have h3 := h.p₃
  have h4 := h.p₄
  have h5 := mul_le_mul_of_nonneg_left h.norm₀ h.l_pos.le
  rw [level, if_neg (by linarith), if_neg (by linarith), if_pos h1]

theorem level_1 {x : V} (hx : ‖x - l • S.z₁‖ < ρ) : level ρ r (l * ‖S.z₀‖) (l * ‖S.z₁‖) x = 3 := by
  have h1 := h.abs_sub_lt hx
  have h2 := abs_lt.1 h1
  have h3 := h.p₃
  have h4 := h.p₅
  have h5 := mul_le_mul_of_nonneg_left h.norm₁ h.l_pos.le
  have h6 := mul_le_mul_of_nonneg_left h.diff₁ h.l_pos.le
  have h7 : ¬|‖x‖ - l * ‖S.z₀‖| < ρ := fun h8 => by
    have h9 : l * |‖S.z₁‖ - ‖S.z₀‖| < 2 * ρ := by
      rw [← abs_of_pos h.l_pos, ← abs_mul]
      have h10 := abs_lt.1 h8
      rw [abs_lt]
      constructor <;> nlinarith
    linarith
  rw [level, if_neg (by linarith), if_neg (by linarith), if_neg h7, if_pos h1]

theorem level_2 {x : V} (hx : ‖x - l • S.z₂‖ < ρ) : level ρ r (l * ‖S.z₀‖) (l * ‖S.z₁‖) x = 4 := by
  have h1 := h.abs_sub_lt hx
  have h2 := abs_lt.1 h1
  have h3 := h.p₃
  have h4 := h.p₆
  have h5 := mul_le_mul_of_nonneg_left h.norm₂ h.l_pos.le
  have h6 := mul_le_mul_of_nonneg_left h.diff₂ h.l_pos.le
  have h6' := mul_le_mul_of_nonneg_left h.diff₃ h.l_pos.le
  have h7 : ¬|‖x‖ - l * ‖S.z₀‖| < ρ := fun h8 => by
    have h9 : l * |‖S.z₂‖ - ‖S.z₀‖| < 2 * ρ := by
      rw [← abs_of_pos h.l_pos, ← abs_mul]
      have h10 := abs_lt.1 h8
      rw [abs_lt]
      constructor <;> nlinarith
    linarith
  have h7' : ¬|‖x‖ - l * ‖S.z₁‖| < ρ := fun h8 => by
    have h9 : l * |‖S.z₂‖ - ‖S.z₁‖| < 2 * ρ := by
      rw [← abs_of_pos h.l_pos, ← abs_mul]
      have h10 := abs_lt.1 h8
      rw [abs_lt]
      constructor <;> nlinarith
    linarith
  rw [level, if_neg (by linarith), if_neg (by linarith), if_neg h7, if_neg h7']

/-- Short words move the small balls off themselves. -/
theorem ball_apart {z : V} (hz : ∀ g ∈ words J (200 * L + 6), g ≠ 1 → δ ≤ ‖S.rot (w g) z - z‖) {g : Rot J}
    (hg : g ∈ words J (200 * L + 6)) {x : V} (hx : ‖x - l • z‖ < ρ) (hx' : ‖S.rot (w g) x - l • z‖ < ρ) : g = 1 := by
  by_contra h1
  have h2 := mul_le_mul_of_nonneg_left (hz g hg h1) h.l_pos.le
  have h3 : l * ‖S.rot (w g) z - z‖ = ‖S.rot (w g) (l • z) - l • z‖ := by
    rw [map_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg h.l_pos.le]
  have h4 : ‖S.rot (w g) (l • z) - l • z‖ ≤ ‖x - l • z‖ + ‖S.rot (w g) x - l • z‖ := by
    have h5 : S.rot (w g) (l • z) - l • z = -(S.rot (w g) (x - l • z)) + (S.rot (w g) x - l • z) := by
      rw [map_sub]
      abel
    rw [h5]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, LinearIsometryEquiv.norm_map]
  have h5 := h.p₃
  linarith

theorem b_sub_v : ‖S.b (l • S.v) - l • S.v‖ ≤ 2 * l * ‖S.v‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_of_nonneg h.l_pos.le]
  linarith

/-- The translated cap set does not meet the axis (first part of (18)). -/
theorem cap_move_fix {x : V} (hx : x ∈ S.cap U r A D) : S.b (S.motion l x) ≠ S.motion l x := by
  intro h1
  have h2 := h.far_τ x
  have h3 := h.lt_norm_of_cap hx
  have h4 : S.b (S.τ x) - S.τ x = -(S.b (l • S.v) - l • S.v) := by
    rw [motion_apply, map_add] at h1
    rw [neg_sub, sub_eq_sub_iff_add_eq_add, h1]
    abel
  rw [h4, norm_neg] at h2
  have h5 := h.b_sub_v
  have h6 := mul_lt_mul_of_pos_left h3 h.ε_pos
  have h7 := h.p₁
  have h8 := hx.2.1
  have h9 := h.A_pos
  have h10 : 0 ≤ l * ‖S.v‖ := mul_nonneg h.l_pos.le (norm_nonneg _)
  linarith

theorem ball_move_fix (hS : S.Good) {x : V} (hx : ‖x‖ < ρ) : S.b (S.motion l x) ≠ S.motion l x := by
  intro h1
  have h2 := hS.perp _ h1
  rw [motion_apply, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at h2
  have h3 := (abs_le.1 (abs_real_inner_le_norm S.v (S.τ x))).1
  rw [LinearIsometryEquiv.norm_map] at h3
  have h4 : l * ‖S.v‖ ≤ ‖x‖ := by
    have h5 : 0 < ‖S.v‖ := h.δ_pos.trans_le h.norm_v
    have h6 : ‖S.v‖ * (l * ‖S.v‖) ≤ ‖S.v‖ * ‖x‖ := by nlinarith
    exact le_of_mul_le_mul_left h6 h5
  have h5 := h.p₃
  have h6 := mul_le_mul_of_nonneg_left h.norm_v h.l_pos.le
  have h7 := h.ρ_pos
  linarith

/-- The images of the cap set and of the ball at the center are far apart along the orbits of `b` (rest of (18),
and (22)). -/
theorem move {x y : V} (hx : x ∈ S.cap U r A D ∨ ‖x‖ < ρ) (hy : y ∈ S.cap U r A D ∨ ‖y‖ < ρ) {i : ℕ} (hi : 0 < i)
    (hi' : i < 100 * L) : (S.b ^ i) (S.motion l x) ≠ S.motion l y := by
  intro h1
  have hlv : ‖l • S.v‖ = l * ‖S.v‖ := by rw [norm_smul, Real.norm_of_nonneg h.l_pos.le]
  have h2 : ‖S.motion l x‖ = ‖S.motion l y‖ := by rw [← h1, LinearIsometryEquiv.norm_map]
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · -- two points of the cap set
    have h3 := h.far_conj i hi hi' x
    have h4 := h.lt_norm_of_cap hx
    have h5 : S.τ.symm ((S.b ^ i) (S.τ x)) = y - S.τ.symm ((S.b ^ i) (l • S.v) - l • S.v) := by
      rw [LinearIsometryEquiv.symm_apply_eq, map_sub, LinearIsometryEquiv.apply_symm_apply]
      rw [motion_apply, motion_apply, map_add] at h1
      rw [sub_sub_eq_add_sub, eq_sub_iff_add_eq, h1]
    have h6 : ‖S.b (S.τ.symm ((S.b ^ i) (S.τ x))) - S.τ.symm ((S.b ^ i) (S.τ x))‖ ≤
        ‖S.b y - y‖ + 4 * l * ‖S.v‖ := by
      rw [h5, map_sub]
      set q := S.τ.symm ((S.b ^ i) (l • S.v) - l • S.v) with hq
      have h8 : ‖q‖ ≤ 2 * (l * ‖S.v‖) := by
        rw [hq, LinearIsometryEquiv.norm_map]
        refine (norm_sub_le _ _).trans ?_
        rw [LinearIsometryEquiv.norm_map, hlv]
        linarith
      have h9 : S.b y - S.b q - (y - q) = (S.b y - y) + (q - S.b q) := by abel
      rw [h9]
      refine (norm_add_le _ _).trans ?_
      have h10 := norm_sub_le q (S.b q)
      rw [S.b.norm_map q] at h10
      linarith
    have h8 := mul_lt_mul_of_pos_left h4 h.ε_pos
    have h9 := h.p₁
    have h10 := hx.2.1
    have h11 := hy.2.1
    linarith
  · exact ((h.motion_ball_lt hy).trans (h.cap_norms hx).2).ne h2.symm
  · exact ((h.motion_ball_lt hx).trans (h.cap_norms hy).2).ne h2
  · -- two points of the ball at the center
    have h3 := mul_le_mul_of_nonneg_left (h.v_move i hi hi') h.l_pos.le
    have h4 : l * ‖(S.b ^ i) S.v - S.v‖ = ‖(S.b ^ i) (l • S.v) - l • S.v‖ := by
      rw [map_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg h.l_pos.le]
    have h5 : (S.b ^ i) (l • S.v) - l • S.v = S.τ y - (S.b ^ i) (S.τ x) := by
      rw [motion_apply, motion_apply, map_add] at h1
      rw [sub_eq_sub_iff_add_eq_add, add_comm, h1]
    have h6 := norm_sub_le (S.τ y) ((S.b ^ i) (S.τ x))
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map] at h6
    have h8 := h.p₃
    rw [h4, h5] at h3
    linarith

/-- **Statement (16).** Outside of the cap set the motion `t⁻¹` does not leave the ball if the direction is good. -/
theorem up (hU : U ⊆ Metric.closedBall 0 r) {y : V} (hy : y ∈ U) (hyR : y ∉ S.cap U r A D)
    (hG : κ * ‖S.b y - y‖ ≤ ⟪y, S.v⟫) : ‖(S.motion l).symm y‖ < r := by
  have hyr : ‖y‖ ≤ r := mem_closedBall_zero_iff.1 (hU hy)
  have h0 : ‖(S.motion l).symm y‖ ^ 2 = ‖y‖ ^ 2 - 2 * (l * ⟪y, S.v⟫) + l ^ 2 * ‖S.v‖ ^ 2 := by
    rw [motion_symm_apply, LinearIsometryEquiv.norm_map, norm_sub_sq_real, inner_smul_right, norm_smul,
      Real.norm_of_nonneg h.l_pos.le, mul_pow]
  have h1 : 0 ≤ κ * ‖S.b y - y‖ := mul_nonneg h.κ_pos.le (norm_nonneg _)
  have h2 : 0 ≤ l * ⟪y, S.v⟫ := mul_nonneg h.l_pos.le (h1.trans hG)
  have h3 := h.p₈
  have h4 := h.r_pos
  refine lt_of_pow_lt_pow_left₀ 2 h4.le ?_
  rw [h0]
  by_cases h5 : ‖y‖ ^ 2 ≤ r ^ 2 - D
  · linarith
  · push Not at h5
    have h6 : A ≤ ‖S.b y - y‖ := by
      by_contra h7
      push Not at h7
      exact hyR ⟨hy, h7, by linarith⟩
    have h7 : κ * A ≤ ⟪y, S.v⟫ := (mul_le_mul_of_nonneg_left h6 h.κ_pos.le).trans hG
    have h8 := mul_le_mul_of_nonneg_left h7 h.l_pos.le
    have h9 := mul_lt_mul_of_pos_left h.p₉ h.l_pos
    have h10 : ‖y‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hyr 2
    nlinarith

/-- **The hypotheses of the count.** Here `U` is the open or the closed ball. -/
theorem capSystem (hS : S.Good) (hw : Function.Injective w) (hwb : w (rotB J) = of true)
    (hU : Metric.ball 0 r ⊆ U) (hU' : U ⊆ Metric.closedBall 0 r) (hUinv : ∀ (g : V ≃ₗᵢ[ℝ] V), ∀ x ∈ U, g x ∈ U) :
    letI := actionOf (S.rot.comp w)
    CapSystem (J := J) (S.motion l).toEquiv U (S.cap U r A D) {x | ‖x‖ < ρ}
      {y | κ * ‖S.b y - y‖ ≤ ⟪y, S.v⟫} (level ρ r (l * ‖S.z₀‖) (l * ‖S.z₁‖)) (l • S.e₁) L := by
  letI := actionOf (S.rot.comp w)
  have hsm : ∀ (g : Rot J) (x : V), g • x = S.rot (w g) x := fun _ _ => rfl
  have hb : ∀ x : V, rotB J • x = S.b x := fun x => by rw [hsm, hwb]; rfl
  have hbs : ∀ x : V, (rotB J)⁻¹ • x = S.b.symm x := fun x => by
    rw [inv_smul_eq_iff, hb, LinearIsometryEquiv.apply_symm_apply]
  have hbz : ∀ (i : ℤ) (x : V), rotB J ^ i • x = S.rot (of true ^ i) x := fun i x => by
    rw [hsm, _root_.map_zpow, hwb]
  have hbn : ∀ (i : ℕ) (x : V), rotB J ^ i • x = (S.b ^ i) x := fun i x => by
    rw [hsm, _root_.map_pow, hwb, _root_.map_pow]
    rfl
  have ht : ∀ x : V, (S.motion l).toEquiv x = S.motion l x := fun _ => rfl
  have hts : ∀ x : V, (S.motion l).toEquiv.symm x = (S.motion l).symm x := fun _ => rfl
  have h0 : ∀ x : V, S.motion l x ∈ {x : V | ‖x‖ < ρ} ↔ ‖x - l • S.z₀‖ < ρ := fun x => by
    rw [Set.mem_setOf_eq, norm_motion]
  have h1 : ∀ x : V, S.motion l (S.motion l x) ∈ {x : V | ‖x‖ < ρ} ↔ ‖x - l • S.z₁‖ < ρ := fun x => by
    rw [Set.mem_setOf_eq, norm_motion_motion]
  have h2 : ∀ x : V, S.motion l (S.b.symm (S.motion l x)) ∈ {x : V | ‖x‖ < ρ} ↔ ‖x - l • S.z₂‖ < ρ := fun x => by
    rw [Set.mem_setOf_eq, norm_motion_b_motion]
  have hsmall : ∀ (z x : V), l * ‖z‖ + ρ ≤ r / 2 → ‖x - l • z‖ < ρ → x ∈ U := fun z x hz hx => by
    refine hU (mem_ball_zero_iff.2 ?_)
    have h3 := (abs_lt.1 (h.abs_sub_lt hx)).2
    have h4 := h.r_pos
    linarith
  have hfalse : of false ∉ Subgroup.zpowers (of true) := of_false_notMem
  exact
    { L_pos := h.L_pos
      inv_U := fun g x hx => hUinv _ x hx
      inv_C := fun g x hx => by
        change ‖S.rot (w g) x‖ < ρ
        rw [LinearIsometryEquiv.norm_map]
        exact hx
      inv_R := fun x => by
        rw [hb]
        have h3 : ‖S.b (S.b x) - S.b x‖ = ‖S.b x - x‖ := by rw [← map_sub, LinearIsometryEquiv.norm_map]
        simp only [cap, Set.mem_setOf_eq, h3, LinearIsometryEquiv.norm_map]
        refine and_congr_left fun _ => ⟨fun h4 => ?_, hUinv _ x⟩
        have h5 := hUinv S.b.symm _ h4
        rwa [LinearIsometryEquiv.symm_apply_apply] at h5
      cyc := fun x _ hx => by
        have hx0 : x ≠ 0 := by
          rintro rfl
          refine hx ?_
          change ‖(0 : V)‖ < ρ
          rw [norm_zero]
          exact h.ρ_pos
        refine isCyclic_of_commute fun g hg g' hg' => hw ?_
        rw [_root_.map_mul, _root_.map_mul]
        exact hS.comm x hx0 _ _ hg hg'
      inv_κ := fun g x => by
        simp only [level, hsm, LinearIsometryEquiv.norm_map]
      κ_C := fun x hx => h.level_C hx
      κ_R := fun x hx => h.level_R hx
      κ_0 := fun x hx => h.level_0 ((h0 x).1 hx)
      κ_1 := fun x hx => h.level_1 ((h1 x).1 hx)
      κ_2 := fun x hx => h.level_2 ((h2 x).1 (by rw [← hbs]; exact hx))
      apart_R := fun g hg x hx hgx => by
        by_contra h3
        have h4 : w g ∉ Subgroup.zpowers (of true) := by
          rintro ⟨i, hi⟩
          refine h3 ⟨i, hw ?_⟩
          change w (rotB J ^ i) = w g
          rw [_root_.map_zpow, hwb]
          exact hi
        have h5 := h.far g hg h4 x
        have h6 := mul_lt_mul_of_pos_left (h.lt_norm_of_cap hx) h.ε_pos
        have h7 := h.p₁
        have h8 := hx.2.1
        have h9 : ‖S.b (S.rot (w g) x) - S.rot (w g) x‖ < A := hgx.2.1
        have h10 : 0 ≤ l * ‖S.v‖ := mul_nonneg h.l_pos.le (norm_nonneg _)
        linarith
      apart_0 := fun g hg x hx hx' => h.ball_apart h.sep₀ hg ((h0 x).1 hx) ((h0 _).1 hx')
      apart_1 := fun g hg x hx hx' => h.ball_apart h.sep₁ hg ((h1 x).1 hx) ((h1 _).1 hx')
      apart_2 := fun g hg x hx hx' => h.ball_apart h.sep₂ hg ((h2 x).1 (by rw [← hbs]; exact hx))
        ((h2 _).1 (by rw [← hbs]; exact hx'))
      inf := fun x i hi hx => by
        rw [hb]
        rw [hbz] at hx
        exact hS.fix x i hi hx
      move_fix := fun x hx => by
        rw [hb]
        rcases hx with hx | hx
        · exact h.cap_move_fix hx
        · exact h.ball_move_fix hS hx
      move := fun x y hx hy i hi hi' => by
        rw [hbn]
        exact h.move hx hy hi hi'
      good := fun y => by
        obtain ⟨i, hi, h3⟩ := h.good y
        refine ⟨i, hi, ?_⟩
        rw [hbn]
        change κ * ‖S.b ((S.b ^ i) y) - (S.b ^ i) y‖ ≤ ⟪(S.b ^ i) y, S.v⟫
        have h4 : S.b ((S.b ^ i) y) - (S.b ^ i) y = (S.b ^ i) (S.b y - y) := by
          rw [map_sub, ← pow_succ_apply, pow_succ']
          rfl
        rw [h4, LinearIsometryEquiv.norm_map]
        exact h3
      up := fun y hy hyR hG => by
        refine hU (mem_ball_zero_iff.2 (h.up hU' hy hyR ?_))
        rcases hG with h3 | h3
        · exact h3
        · rw [hb] at h3
          rw [h3, sub_self, norm_zero, mul_zero, real_inner_comm, hS.perp y h3]
      sub_1 := fun x hx => hsmall S.z₁ x h.p₅ ((h1 x).1 hx)
      sub_2 := fun x hx => hsmall S.z₂ x h.p₆ ((h2 x).1 (by rw [← hbs]; exact hx))
      c_fix := by rw [hb, map_smul, hS.fix_e₁]
      tc_fix := by rw [hb, ht, motion_e₁, map_smul, hS.fix_e₂]
      tc_ne := by
        rw [ht, motion_e₁]
        intro h3
        have h4 : S.e₂ = S.e₁ := smul_right_injective V h.l_pos.ne' h3
        have h5 := hS.perp _ hS.fix_e₁
        have h6 := hS.perp _ hS.fix_e₂
        have h7 : S.v = 0 := by
          have h8 : ‖S.τ S.e₁‖ = ‖S.e₁‖ := S.τ.norm_map _
          have h9 : ⟪S.v, S.v⟫ = 0 := by
            have h10 : ⟪S.τ S.e₁, S.e₁⟫ = ‖S.e₁‖ ^ 2 := by
              rw [v, h4, inner_sub_left, real_inner_self_eq_norm_sq] at h5
              linarith
            rw [real_inner_self_eq_norm_sq, v, h4, norm_sub_sq_real, h8, real_inner_comm, h10]
            ring
          exact inner_self_eq_zero.1 h9
        have h8 := h.δ_pos.trans_le h.norm_v
        rw [h7, norm_zero] at h8
        exact lt_irrefl _ h8
      axis := fun y hy hyc => by
        rw [hb] at hy ⊢
        rw [ht, motion_e₁] at hyc
        rw [hts, motion_symm_eq, map_add, map_smul, hS.fix_e₁]
        intro h3
        refine hS.axis_inter (g := (of false)⁻¹) (fun h4 => hfalse (by simpa using Subgroup.inv_mem _ h4))
          (sub_ne_zero.2 hyc) (by rw [map_sub, map_smul, hy, hS.fix_e₂]) ?_
        rw [_root_.map_inv]
        exact add_right_cancel h3
      axis' := fun y y' hy hy' hyc i hi => by
        rw [hb] at hy hy'
        rw [ht, motion_e₁] at hyc
        rw [hbz, hts, hts, motion_symm_eq, motion_symm_eq, map_add] at hi
        have h3 : S.rot (of true ^ i) (l • S.e₁) = l • S.e₁ := by
          have h4 : rotB J ^ i • (l • S.e₁) = l • S.e₁ := by
            refine MulAction.mem_stabilizer_iff.1 (Subgroup.zpow_mem _ (MulAction.mem_stabilizer_iff.2 ?_) i)
            rw [hb, map_smul, hS.fix_e₁]
          rwa [hbz] at h4
        rw [h3] at hi
        have h5 := add_right_cancel hi
        have h6 : S.rot (of false * of true ^ i * (of false)⁻¹) (y - l • S.e₂) = y' - l • S.e₂ := by
          rw [rot_mul_apply, rot_mul_apply, _root_.map_inv]
          change S.τ (S.rot (of true ^ i) (S.τ.symm (y - l • S.e₂))) = _
          rw [h5, LinearIsometryEquiv.apply_symm_apply]
        by_cases h7 : i = 0
        · rw [h7, zpow_zero, mul_one, mul_inv_cancel, _root_.map_one] at h6
          exact sub_left_injective h6
        · refine (hS.axis_inter (conj_notMem h7) (sub_ne_zero.2 hyc)
            (by rw [map_sub, map_smul, hy, hS.fix_e₂]) ?_).elim
          rw [h6, map_sub, map_smul, hy', hS.fix_e₂]
      two := fun Y₁ Y₂ Y₃ h3 h4 h5 T h6 h7 => by
        refine hS.two l h3 h4 (fun x hx hx' => ?_) h6 h7 fun x hx hx' => ?_
        · have h8 := h5 x hx hx'
          rwa [hb] at h8
        · by_contra h8
          refine hx' (mem_runEnds.2 ⟨hx, ?_⟩)
          rwa [hb] }

end Small

end RotationData

end Paper4
