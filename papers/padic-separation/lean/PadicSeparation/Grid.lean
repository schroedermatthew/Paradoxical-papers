import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! §2. Finite squares, including points on their edges. -/
noncomputable section
namespace PadicSeparation
variable {R : ℝ} {J : ℕ}

def slot (h : 0 < R) (j : 0 < J) (x : ℝ) (hx : |x| ≤ R) : Fin J :=
  ⟨⌊(x+R)*J/(3*R)⌋₊,by
    have jp : 0 < (J:ℝ) := by exact_mod_cast j
    have t : 0 ≤ x+R := by linarith [(abs_le.mp hx).1]
    rw [Nat.floor_lt (by positivity),div_lt_iff₀ (by positivity)]
    nlinarith [(abs_le.mp hx).2]⟩

theorem width (h : 0 < R) (j : 0 < J) (x y : ℝ) (hx : |x| ≤ R) (hy : |y| ≤ R)
    (same : slot h j x hx = slot h j y hy) :
    |x-y| * J ≤ 3*R := by
  have le (a b : ℝ) (ha : |a| ≤ R) (hb : |b| ≤ R)
      (eq : slot h j a ha = slot h j b hb) : (a-b)*J ≤ 3*R := by
    have l : (↑(slot h j b hb).val:ℝ) ≤ (b+R)*J/(3*R) :=
      Nat.floor_le (div_nonneg (mul_nonneg (by linarith [(abs_le.mp hb).1])
        (Nat.cast_nonneg _)) (by positivity))
    rw [← eq,le_div_iff₀ (by positivity)] at l
    have u : (a+R)*J/(3*R) < (↑(slot h j a ha).val:ℝ)+1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ (by positivity)] at u
    linarith
  rcases le_total x y with a|a
  · rw [abs_of_nonpos (sub_nonpos.mpr a),neg_sub]
    exact le y x hy hx same.symm
  rw [abs_of_nonneg (sub_nonneg.mpr a)]
  exact le x y hx hy same

def square (h : 0 < R) (j : 0 < J) (z : ℂ) (hz : ‖z‖ ≤ R) : Fin J × Fin J :=
  (slot h j z.re ((Complex.abs_re_le_norm z).trans hz),
    slot h j z.im ((Complex.abs_im_le_norm z).trans hz))

theorem square_dist (h : 0 < R) (j : 0 < J) {z w : ℂ} {hz : ‖z‖ ≤ R} {hw : ‖w‖ ≤ R}
    (same : square h j z hz = square h j w hw) :
    ‖z-w‖*J ≤ 6*R := by
  have re := width h j _ _ _ _ (Prod.mk.inj same).1
  have im := width h j _ _ _ _ (Prod.mk.inj same).2
  have u := mul_le_mul_of_nonneg_right (Complex.norm_le_abs_re_add_abs_im (z-w))
    (Nat.cast_nonneg (α := ℝ) J)
  rw [Complex.sub_re,Complex.sub_im] at u
  linarith

end PadicSeparation
