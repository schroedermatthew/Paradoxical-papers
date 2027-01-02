import FOne.Cost

/-!
# Bounds for the finite cosine energy

Folding each coordinate into the interval [0, π] preserves the integer
cosine modes and contracts distances. For each bit and frequency the
negative curvature absorbs the drift up to a uniform error.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical
open Finset Real

namespace FOne

private theorem cos_fold (x : ℝ) : cos (arccos (cos x)) = cos x :=
  cos_arccos (neg_one_le_cos x) (cos_le_one x)

private theorem sin_fold (x : ℝ) : sin (arccos (cos x)) = |sin x| := by
  rw [sin_arccos, ← sin_sq, sqrt_sq_eq_abs]

/-- Folding into `[0, π]` cannot increase the distance between two angles. -/
theorem fold_abs (x y : ℝ) :
    |Real.arccos (Real.cos x) - Real.arccos (Real.cos y)| ≤ |x - y| := by
  have hπ : |arccos (cos x) - arccos (cos y)| ≤ π :=
    abs_sub_le_iff.mpr
      ⟨(sub_le_self _ (arccos_nonneg _)).trans (arccos_le_pi _),
       (sub_le_self _ (arccos_nonneg _)).trans (arccos_le_pi _)⟩
  by_cases hxy : |x - y| ≤ π
  · apply (strictAntiOn_cos.le_iff_ge ⟨abs_nonneg _, hxy⟩ ⟨abs_nonneg _, hπ⟩).mp
    rw [cos_abs, cos_abs, cos_sub, cos_sub, cos_fold, cos_fold, sin_fold, sin_fold,
      ← abs_mul]
    exact add_le_add_right (le_abs_self _) _
  · exact hπ.trans (le_of_not_ge hxy)

/-- Integer multiples of an angle have cosines determined by its cosine. -/
private theorem cos_mul_fold (x : ℝ) (j : ℕ) :
    cos ((j : ℝ) * arccos (cos x)) = cos ((j : ℝ) * x) := by
  have step (k t : ℝ) :
      cos ((k + 2) * t) = 2 * cos ((k + 1) * t) * cos t - cos (k * t) := by
    rw [eq_sub_iff_add_eq, cos_add_cos,
      show ((k + 2) * t + k * t) / 2 = (k + 1) * t by ring,
      show ((k + 2) * t - k * t) / 2 = t by ring]
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using cos_fold x
  | more j hj hj' =>
    push_cast at hj' ⊢
    rw [step, step _ x, hj', hj, cos_fold]

/-- Folding the coordinates preserves the heat of every finite list of modes. -/
theorem heat_fold (n : ℕ) {m : ℕ} (A : Tests m) (u : Vec m) :
    heat n A (fun i => Real.arccos (Real.cos (u i))) = heat n A u := by
  simp only [heat, moment, cos_mul_fold]

private theorem abs_ind_mul_le_one (a : Prop) {t : ℝ} (ht : |t| ≤ 1) :
    |ind a * t| ≤ 1 := by
  by_cases ha : a
  · simpa [ind, ha] using ht
  · simp [ind, ha]

private theorem moment_bound {m : ℕ} (A : Tests m) (u : Vec m) (b : Bool) (k : ℕ) :
    moment A u b k ^ 2 / m ≤ (m : ℝ) := by
  have h : |moment A u b k| ≤ (m : ℝ) := by
    unfold moment
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin m, (1 : ℝ) :=
        sum_le_sum fun i _ => abs_ind_mul_le_one _ (abs_cos_le_one _)
      _ = _ := by simp
  have hs : moment A u b k ^ 2 ≤ (m : ℝ) ^ 2 :=
    sq_le_sq.mpr (h.trans (le_abs_self _))
  refine (div_le_div_of_nonneg_right hs (Nat.cast_nonneg m)).trans_eq ?_
  rw [sq, mul_self_div_self]

/-- Each of the `2 * n` normalized squared moments contributes at most `m`. -/
theorem heat_le (n : ℕ) {m : ℕ} (A : Tests m) (u : Vec m) :
    heat n A u ≤ 2 * (n : ℝ) * m := by
  calc
    heat n A u ≤ ∑ _b : Bool, ∑ _j ∈ range n, (m : ℝ) :=
      sum_le_sum fun b _ => sum_le_sum fun j _ => moment_bound A u b (j + 1)
    _ = _ := by simp [mul_assoc]

/-- One coordinate of the trace minus the scaled drift, with dimension
`d`, moment `M`, frequency `k` and test `a`. -/
private def traceTerm (P d M k : ℝ) (a : Prop) (x : ℝ) : ℝ :=
  (2 * (ind a * k * sin (k * x)) ^ 2 - 2 * M * ind a * k ^ 2 * cos (k * x)) / d -
    (1 / P ^ 4) * (2 * M * (-(ind a * k * sin (k * x))) / d * x)

/-- Young's inequality charges the drift to one squared moment and an
error of at most `16 / P^8` per coordinate. -/
private theorem traceTerm_le (P d M k : ℝ) (a : Prop) (x : ℝ) (hd : 0 ≤ d)
    (hx : |x| ≤ 4) :
    traceTerm P d M k a x ≤
      (2 * k ^ 2 / d + ((M * k / d) ^ 2 + 16 / P ^ 8)) -
        (2 * M * k ^ 2 / d) * (ind a * cos (k * x)) := by
  let s := ind a * sin (k * x)
  have hs : |s| ≤ 1 := abs_ind_mul_le_one _ (abs_sin_le_one _)
  have hs2 : s ^ 2 ≤ 1 := by
    simpa using sq_le_sq' (abs_le.mp hs).1 (abs_le.mp hs).2
  have hsx : |s * x| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg x) hs).trans hx
  have he : (s * x / P ^ 4) ^ 2 ≤ 16 / P ^ 8 := by
    have hsq : (s * x) ^ 2 ≤ (4 : ℝ) ^ 2 := sq_le_sq.mpr (hsx.trans (le_abs_self _))
    rw [div_pow, ← pow_mul]
    apply div_le_div_of_nonneg_right _ (show 0 ≤ P ^ 8 by positivity)
    norm_num at hsq
    exact hsq
  have young := (two_mul_le_add_sq (M * k / d) (s * x / P ^ 4)).trans
    (add_le_add_right he _)
  calc
    traceTerm P d M k a x =
        2 * k ^ 2 / d * s ^ 2 + 2 * (M * k / d) * (s * x / P ^ 4) -
          (2 * M * k ^ 2 / d) * (ind a * cos (k * x)) := by
      unfold traceTerm s
      ring
    _ ≤ _ := sub_le_sub (add_le_add (mul_le_of_le_one_right (by positivity) hs2) young) le_rfl

/-- Summing over the coordinates recovers the cosine moment in the last
term. Its coefficient of `-2` leaves one negative copy after Young's bound. -/
private theorem trace_mode {n m : ℕ} {P : ℝ} (h : Scale n m P) (A : Tests m)
    (u : Vec m) (hu : ∀ i, |u i| ≤ 4) (b : Bool) (j : ℕ) (hj : j ∈ range n) :
    (∑ i, traceTerm P m (moment A u b (j + 1)) ((j : ℝ) + 1) (A i b) (u i)) ≤
      -(moment A u b (j + 1) ^ 2 / m) + (2 * (n : ℝ) ^ 2 + 16 * m / P ^ 8) := by
  let k := (j : ℝ) + 1
  let M := moment A u b (j + 1)
  have hk : 1 ≤ k := le_add_of_nonneg_left (Nat.cast_nonneg j)
  have hkn : k ≤ (n : ℝ) := by
    unfold k
    exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj)
  have hM : ∑ i, ind (A i b) * cos (k * u i) = M := by
    simp only [M, moment, k, Nat.cast_add, Nat.cast_one]
  have hm := h.mpos
  calc
    _ ≤ ∑ i, ((2 * k ^ 2 / m + ((M * k / m) ^ 2 + 16 / P ^ 8)) -
          (2 * M * k ^ 2 / m) * (ind (A i b) * cos (k * u i))) :=
      sum_le_sum fun i _ => traceTerm_le P m M k (A i b) (u i) hm.le (hu i)
    _ = -(k ^ 2 * (M ^ 2 / m)) + (2 * k ^ 2 + 16 * m / P ^ 8) := by
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← mul_sum, hM]
      have hp := h.pos
      field_simp
      ring
    _ ≤ _ := by
      have hneg : M ^ 2 / m ≤ k ^ 2 * (M ^ 2 / m) :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ hk)
      have hsq := pow_le_pow_left₀ (le_trans zero_le_one hk) hkn 2
      exact add_le_add (neg_le_neg hneg)
        (add_le_add_left (mul_le_mul_of_nonneg_left hsq (by norm_num)) _)

/-- The two bits and the `n` frequencies cost at most `4*n^3 + 32*n*m/P^8`.
We only need `P^9 ≤ m` from the size hypothesis. -/
private theorem trace_error {n m : ℕ} {P : ℝ} (h : Scale n m P) :
    2 * (n : ℝ) * (2 * (n : ℝ) ^ 2 + 16 * m / P ^ 8) ≤ (m : ℝ) / P ^ 6 := by
  have hp := h.pos
  have hn : (n : ℝ) ≤ P := by
    refine le_trans ?_ h.modes
    exact_mod_cast Nat.le_self_pow (by decide : 3 ≠ 0) n
  have hn3 : (n : ℝ) ^ 3 * P ^ 8 ≤ m := by
    calc
      _ ≤ P * P ^ 8 := mul_le_mul_of_nonneg_right h.modes (by positivity)
      _ = P ^ 9 := by ring
      _ ≤ P ^ 160 := pow_le_pow_right₀ h.one (by decide)
      _ ≤ _ := h.size
  have hc : 4 + 32 * P ≤ P ^ 2 := by
    have h36 : 36 ≤ P := by linarith only [h.large]
    linarith only [h.one, mul_le_mul_of_nonneg_right h36 hp.le]
  calc
    _ = (4 * ((n : ℝ) ^ 3 * P ^ 8) + 32 * n * m) / P ^ 8 := by
      field_simp
      ring
    _ ≤ ((4 + 32 * P) * m) / P ^ 8 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [hn3, mul_le_mul_of_nonneg_right hn h.mpos.le]
    _ ≤ (P ^ 2 * m) / P ^ 8 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc h.mpos.le) (by positivity)
    _ = _ := by field_simp

/-- Trace bound for the drift-corrected heat cost on the coordinate box. -/
theorem heat_trace {n m : ℕ} {P : ℝ} (h : Scale n m P) (A : Tests m) (u : Vec m)
    (hu : ∀ i, |u i| ≤ 4) :
    (∑ i, curve n A u i) - (1 / P ^ 4) * (∑ i, slope n A u i * u i) ≤
      -heat n A u + (m : ℝ) / P ^ 6 := by
  calc
    _ = ∑ b : Bool, ∑ j ∈ range n, ∑ i,
          traceTerm P m (moment A u b (j + 1)) ((j : ℝ) + 1) (A i b) (u i) := by
      simp only [curve, slope, traceTerm, sum_mul, mul_sum, ← sum_sub_distrib]
      rw [sum_comm]
      exact sum_congr rfl fun b _ => sum_comm
    _ ≤ ∑ b : Bool, ∑ j ∈ range n,
          (-(moment A u b (j + 1) ^ 2 / m) + (2 * (n : ℝ) ^ 2 + 16 * m / P ^ 8)) :=
      sum_le_sum fun b _ => sum_le_sum fun j hj => trace_mode h A u hu b j hj
    _ = -heat n A u + 2 * (n : ℝ) * (2 * (n : ℝ) ^ 2 + 16 * m / P ^ 8) := by
      simp only [heat, sum_add_distrib, sum_neg_distrib, sum_const,
        card_range, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat,
        mul_assoc, mul_add]
    _ ≤ _ := add_le_add_right (trace_error h) _

end FOne
