import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Paper 11: the numbers of the finite test (Section 3.2)

The sums `X_j` and `Y_j` over one full list satisfy two inequalities at each level. If `k < h ^ (2 m)`, then `X_0 = k` and `Y_0 - k < h`.
-/

namespace Paper11

/-- **The estimates of Section 3.2.** Here `h = d - 1`. -/
theorem level_estimates {h m k : ℕ} (hh : 1 ≤ h) (hm : 1 ≤ m) (hk : k < h ^ (2 * m)) (X Y : ℕ → ℕ) (hX0 : X 0 ≤ k) (hXm : X m = 0)
    (hlo : ∀ j < m, (h + 1) * k ≤ h * X j + Y j) (hhi : ∀ j < m, h * Y j + X (j + 1) ≤ (h + 1) * k) : X 0 = k ∧ k ≤ Y 0 ∧ Y 0 < k + h := by
  -- `b_j = k - X_j`
  let b : ℕ → ℤ := fun j => (k : ℤ) - X j
  have h1 : ∀ j < m, (h : ℤ) * b j ≤ Y j - k := fun j hj => by
    have h2 := hlo j hj
    have h3 : ((h : ℤ) + 1) * k ≤ h * X j + Y j := by exact_mod_cast h2
    change (h : ℤ) * (k - X j) ≤ _
    linarith
  have h2 : ∀ j < m, (h : ℤ) * (Y j - k) ≤ b (j + 1) := fun j hj => by
    have h3 := hhi j hj
    have h4 : (h : ℤ) * Y j + X (j + 1) ≤ (h + 1) * k := by exact_mod_cast h3
    change _ ≤ (k : ℤ) - X (j + 1)
    linarith
  have hh' : (0 : ℤ) ≤ h := Int.natCast_nonneg h
  have h3 : ∀ j < m, (h : ℤ) ^ 2 * b j ≤ b (j + 1) := fun j hj => by
    have h4 := mul_le_mul_of_nonneg_left (h1 j hj) hh'
    calc (h : ℤ) ^ 2 * b j = h * (h * b j) := by ring
      _ ≤ h * (Y j - k) := h4
      _ ≤ _ := h2 j hj
  have h4 : ∀ i j, i + j ≤ m → (h : ℤ) ^ (2 * j) * b i ≤ b (i + j) := fun i j => by
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      calc (h : ℤ) ^ (2 * (j + 1)) * b i = h ^ 2 * (h ^ (2 * j) * b i) := by ring
        _ ≤ h ^ 2 * b (i + j) := mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
        _ ≤ b (i + j + 1) := h3 (i + j) (by omega)
  have hbm : b m = k := by change (k : ℤ) - X m = k; rw [hXm]; simp
  have hk' : (k : ℤ) < h ^ (2 * m) := by exact_mod_cast hk
  have hb0 : 0 ≤ b 0 := by change (0 : ℤ) ≤ k - X 0; have : (X 0 : ℤ) ≤ k := by exact_mod_cast hX0
                           linarith
  -- the first estimate
  have h5 : b 0 = 0 := by
    have h6 := h4 0 m (by omega)
    rw [zero_add, hbm] at h6
    by_contra h7
    have h8 : 1 ≤ b 0 := by omega
    have h9 : (h : ℤ) ^ (2 * m) * 1 ≤ h ^ (2 * m) * b 0 := mul_le_mul_of_nonneg_left h8 (by positivity)
    linarith
  have h6 : X 0 = k := by
    have h7 : (k : ℤ) - X 0 = 0 := h5
    have h8 : (X 0 : ℤ) = k := by linarith
    exact_mod_cast h8
  have h7 : (0 : ℤ) ≤ Y 0 - k := by have h8 := h1 0 (by omega); rw [h5, mul_zero] at h8; exact h8
  refine ⟨h6, by have : (k : ℤ) ≤ Y 0 := by linarith
                 exact_mod_cast this, ?_⟩
  -- the second estimate
  have h8 := h4 1 (m - 1) (by omega)
  rw [show 1 + (m - 1) = m by omega, hbm] at h8
  have h9 := h2 0 (by omega)
  rw [zero_add] at h9
  by_contra h10
  have h11 : (h : ℤ) ≤ Y 0 - k := by
    have : k + h ≤ Y 0 := by omega
    have : (k : ℤ) + h ≤ Y 0 := by exact_mod_cast this
    linarith
  have h12 : (h : ℤ) ^ (2 * m) ≤ k := by
    calc (h : ℤ) ^ (2 * m) = h ^ (2 * (m - 1)) * (h * h) := by
          rw [← pow_two, ← pow_add]; congr 1; omega
      _ ≤ h ^ (2 * (m - 1)) * b 1 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h11 hh').trans h9) (by positivity)
      _ ≤ k := h8
  linarith

/-! ### The endpoint of the test -/

/-- The value `x_j = (k - h ^ (2 j)) / d` for `k = h ^ (2 m)`. -/
def endX (h m j : ℕ) : ℕ := (h ^ (2 * m) - h ^ (2 * j)) / (h + 1)

/-- The value `y_j = (k + h ^ (2 j + 1)) / d` for `k = h ^ (2 m)`. -/
def endY (h m j : ℕ) : ℕ := (h ^ (2 * m) + h ^ (2 * j + 1)) / (h + 1)

theorem endX_spec {h m j : ℕ} (hh : 1 ≤ h) (hj : j ≤ m) : (h + 1) * endX h m j + h ^ (2 * j) = h ^ (2 * m) := by
  have h1 : h + 1 ∣ h ^ (2 * m) - h ^ (2 * j) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
    have h2 : h + 1 ∣ (h ^ 2) ^ n - 1 := by
      have h3 : h ^ 2 - 1 ∣ (h ^ 2) ^ n - 1 := Nat.sub_one_dvd_pow_sub_one _ n
      refine dvd_trans ⟨h - 1, ?_⟩ h3
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hh
      rw [Nat.add_sub_cancel_left]
      refine Nat.sub_eq_of_eq_add ?_
      ring
    have h4 : h ^ (2 * (j + n)) - h ^ (2 * j) = h ^ (2 * j) * ((h ^ 2) ^ n - 1) := by
      rw [Nat.mul_sub, mul_one, ← pow_mul, ← pow_add, mul_add]
    rw [h4]; exact Dvd.dvd.mul_left h2 _
  rw [endX, Nat.mul_div_cancel' h1]
  exact Nat.sub_add_cancel (Nat.pow_le_pow_right hh (by omega))

theorem endY_eq {h m j : ℕ} (hh : 1 ≤ h) (hj : j ≤ m) : endY h m j = endX h m j + h ^ (2 * j) := by
  have h1 := endX_spec (m := m) hh hj
  have h2 : h ^ (2 * m) + h ^ (2 * j + 1) = (h + 1) * (endX h m j + h ^ (2 * j)) := by rw [← h1]; ring
  rw [endY, h2, Nat.mul_div_cancel_left _ (Nat.succ_pos h)]

/-- **The endpoint of the test** (Section 3.2). At `k = h ^ (2 m)` the constant values on each interface satisfy every requirement with equality,
except that the sum at `P_0` is `k - 1`. -/
theorem endpoint {h m : ℕ} (hh : 1 ≤ h) : (h + 1) * endX h m 0 + 1 = h ^ (2 * m) ∧ endX h m m = 0 ∧
    (∀ j < m, h * endX h m j + endY h m j = h ^ (2 * m)) ∧ (∀ j < m, h * endY h m j + endX h m (j + 1) = h ^ (2 * m)) ∧ (h + 1) ∣ h ^ (2 * m) - 1 := by
  have h0 := endX_spec (m := m) hh (Nat.zero_le m)
  rw [mul_zero, pow_zero] at h0
  refine ⟨h0, by simp [endX], fun j hj => ?_, fun j hj => ?_, ⟨endX h m 0, by omega⟩⟩
  · rw [endY_eq hh hj.le, ← endX_spec (m := m) hh hj.le]; ring
  · have h1 := endX_spec (m := m) hh hj.le
    have h2 := endX_spec (m := m) hh (Nat.succ_le_of_lt hj)
    have h3 : (h + 1) * (h * endY h m j + endX h m (j + 1)) = (h + 1) * h ^ (2 * m) := by
      rw [endY_eq hh hj.le]
      calc (h + 1) * (h * (endX h m j + h ^ (2 * j)) + endX h m (j + 1))
          = h * ((h + 1) * endX h m j + h ^ (2 * j)) + ((h + 1) * endX h m (j + 1) + h ^ (2 * (j + 1))) := by ring
        _ = (h + 1) * h ^ (2 * m) := by rw [h1, h2]; ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos h) h3

end Paper11
