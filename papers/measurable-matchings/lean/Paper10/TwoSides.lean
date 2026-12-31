import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Paper 10: the numbers in the proof of Lemma 9 (Section 8)

`x k` is the measure of the set `D_k`, and `ν k` is the measure of its set of neighbors.
-/

namespace Paper10

/-- The estimate in the proof of Lemma 9(a). -/
theorem linear_growth {i : ℕ} {x ν : ℕ → ℝ} {p : ℝ} (h23 : ∀ k < i, x 0 + ν k ≤ x (k + 1)) (hν : ∀ k < i, x k ≤ ν k) (hp : x i ≤ p) :
    x 0 ≤ p / (i + 1) := by
  have h1 : ∀ k ≤ i, (k + 1) * x 0 ≤ x k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have h2 := ih (by omega)
      have h3 := h23 k (by omega)
      have h4 := hν k (by omega)
      push_cast
      linarith
  rw [le_div_iff₀ (by positivity)]
  linarith [h1 i le_rfl]

/-- The estimate in the proof of Lemma 9(b). -/
theorem two_sided_decay {i : ℕ} (hi : 1 ≤ i) {x ν : ℕ → ℝ} {a η : ℝ} (ha : 0 < a) (hη : 0 < η) (hθ : η * a / 2 < 1)
    (h0 : ∀ k, 0 ≤ x k) (hx : ∀ k, x k ≤ a) (h23 : ∀ k < i, x 0 + ν k ≤ x (k + 1))
    (h22 : ∀ k < i, x k + η * (x k * (a - x k)) ≤ ν k) : x 0 ≤ a * ((1 + η * a / 2)⁻¹) ^ ((i - 1) / 2) := by
  set θ := η * a / 2 with hθ'
  have hθ0 : 0 < θ := by positivity
  set q := (1 + θ)⁻¹ with hq
  have hq0 : 0 < q := by positivity
  have hq1 : 1 - θ ≤ q := by
    rw [hq, le_inv_comm₀ (by linarith) (by linarith), ← one_div, le_div_iff₀ (by linarith)]
    nlinarith
  have hmono : ∀ k < i, x k ≤ x (k + 1) := fun k hk => by
    have h1 := h23 k hk
    have h2 := h22 k hk
    have h3 : 0 ≤ η * (x k * (a - x k)) := mul_nonneg hη.le (mul_nonneg (h0 k) (by linarith [hx k]))
    linarith [h0 0]
  have hmono' : ∀ j k, j ≤ k → k ≤ i → x j ≤ x k := by
    intro j k hjk hk
    induction k, hjk using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact (ih (by omega)).trans (hmono k (by omega))
  -- the first half
  have hlow : ∀ k < i, x k ≤ a / 2 → x k ≤ q * x (k + 1) := by
    intro k hk h
    have h1 : (1 + θ) * x k ≤ x (k + 1) := by
      have h2 : θ * x k ≤ η * (x k * (a - x k)) := by
        rw [hθ']
        have h3 : a / 2 * x k ≤ x k * (a - x k) := by nlinarith [h0 k]
        nlinarith
      linarith [h23 k hk, h22 k hk, h0 0]
    calc x k = q * ((1 + θ) * x k) := by rw [hq]; field_simp
      _ ≤ q * x (k + 1) := by gcongr
  -- the second half
  have hhigh : ∀ k < i, a / 2 ≤ x k → a - x (k + 1) ≤ q * (a - x k) := by
    intro k hk h
    have h1 : a - x (k + 1) ≤ (1 - θ) * (a - x k) := by
      have h2 : θ * (a - x k) ≤ η * (x k * (a - x k)) := by
        rw [hθ']
        have h3 : a / 2 * (a - x k) ≤ x k * (a - x k) := by nlinarith [hx k]
        nlinarith
      linarith [h23 k hk, h22 k hk, h0 0]
    have h2 : 0 ≤ a - x k := by linarith [hx k]
    calc a - x (k + 1) ≤ (1 - θ) * (a - x k) := h1
      _ ≤ q * (a - x k) := by gcongr
  set r := (i - 1) / 2 with hr
  rcases le_total (x r) (a / 2) with h | h
  · have h1 : ∀ k ≤ r, x 0 ≤ q ^ k * x k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have h2 := hlow k (by omega) ((hmono' k r (by omega) (by omega)).trans h)
        calc x 0 ≤ q ^ k * x k := ih (by omega)
          _ ≤ q ^ k * (q * x (k + 1)) := by gcongr
          _ = q ^ (k + 1) * x (k + 1) := by ring
    calc x 0 ≤ q ^ r * x r := h1 r le_rfl
      _ ≤ q ^ r * a := by gcongr; exact hx r
      _ = a * q ^ r := mul_comm _ _
  · have h1 : ∀ k, r + k ≤ i - 1 → a - x (r + k) ≤ q ^ k * (a - x r) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have h2 := hhigh (r + k) (by omega) (h.trans (hmono' r (r + k) (by omega) (by omega)))
        calc a - x (r + (k + 1)) ≤ q * (a - x (r + k)) := h2
          _ ≤ q * (q ^ k * (a - x r)) := by gcongr; exact ih (by omega)
          _ = q ^ (k + 1) * (a - x r) := by ring
    have h2 : x 0 ≤ a - x (i - 1) := by
      have h3 := h23 (i - 1) (by omega)
      rw [Nat.sub_add_cancel hi] at h3
      have h4 := h22 (i - 1) (by omega)
      have h5 : 0 ≤ η * (x (i - 1) * (a - x (i - 1))) := mul_nonneg hη.le (mul_nonneg (h0 _) (by linarith [hx (i - 1)]))
      linarith [hx i]
    have h3 := h1 (i - 1 - r) (by omega)
    rw [show r + (i - 1 - r) = i - 1 by omega] at h3
    have hq2 : q ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    calc x 0 ≤ q ^ (i - 1 - r) * (a - x r) := h2.trans h3
      _ ≤ q ^ r * a := by
          gcongr ?_ * ?_
          · linarith [hx r]
          · exact pow_le_pow_of_le_one hq0.le hq2 (by omega)
          · linarith [h0 r]
      _ = a * q ^ r := mul_comm _ _

/-- The bounds of the proof of Lemma 9(b) can be summed with the factors `i`. -/
theorem summable_decay {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : Summable fun i : ℕ => ((i : ℝ) + 1) * q ^ ((i - 1) / 2) := by
  set s := Real.sqrt q with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hq0
  have hs1 : s < 1 := by rw [hs, Real.sqrt_lt' one_pos]; simpa using hq1
  have hs2 : s ^ 2 = q := Real.sq_sqrt hq0.le
  have h1 : Summable fun i : ℕ => ((i : ℝ) ^ 1 * s ^ i + s ^ i) * (s ^ 2)⁻¹ :=
    ((summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hs0.le])).add
      (summable_geometric_of_lt_one hs0.le hs1)).mul_right _
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) h1
  have h2 : q ^ ((i - 1) / 2) ≤ s ^ i * (s ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← hs2, ← pow_mul, ← pow_add]
    exact pow_le_pow_of_le_one hs0.le hs1.le (by omega)
  calc ((i : ℝ) + 1) * q ^ ((i - 1) / 2) ≤ ((i : ℝ) + 1) * (s ^ i * (s ^ 2)⁻¹) := by gcongr
    _ = _ := by ring

end Paper10
