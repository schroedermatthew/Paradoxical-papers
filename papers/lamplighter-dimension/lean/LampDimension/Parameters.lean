import LampDimension.InnerRatio
import LampDimension.SampleSize

/-! # §4. Simultaneous numerical choices for the two description windows -/

noncomputable section
open scoped Classical
namespace LampDimension.Routes


theorem parameters :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) (ε : ℝ), 0 < s → 0 < ε → ε ≤ 1/2 →
      ∃ h r m : ℕ, m = h + 2*s ∧
        let u := (s:ℝ)/ε
        let H := (desc m m (r+2*s)).card
        (1-ε/4)*(H:ℝ) ≤ (desc m h r).card ∧
        (↑(2*(r+2*s+4*m+m)):ℝ) ≤ C*u^2 ∧
        (↑(2*m):ℝ) ≤ C*u ∧
        (Copies.copies (H*H) ((2*m+1)*2) ε : ℝ) ≤ C*ε⁻¹*u^2*Real.log (u+1) := by
  refine ⟨1000000,by norm_num,?_⟩
  intro s ε ps pe le
  let u := (s:ℝ)/ε
  have uε : ε*u = s := mul_div_cancel₀ _ pe.ne'
  have su : (1:ℝ) ≤ s := by exact_mod_cast ps
  have hu : 1 ≤ u := (le_div_iff₀ pe).mpr (by linarith)
  have pu : 0 < u := zero_lt_one.trans_le hu
  have ss : 2*(s:ℝ) ≤ u := by linarith [mul_le_mul_of_nonneg_right le pu.le]
  let h := ⌈16*u⌉₊
  let m := h+2*s
  let r := ⌈16*(dim m:ℝ)*u⌉₊
  have lh : 16*(s:ℝ) ≤ ε*h := by
    have a : 16*u ≤ (h:ℝ) := Nat.le_ceil _
    linarith [mul_le_mul_of_nonneg_left a pe.le]
  have lr : 16*(dim m:ℝ)*s ≤ ε*r := by
    have a : 16*(dim m:ℝ)*u ≤ (r:ℝ) := Nat.le_ceil _
    calc
      _ = ε*(16*(dim m:ℝ)*u) := by rw [← uε]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left a pe.le
  have top : (h:ℝ) < 16*u+1 := Nat.ceil_lt_add_one (by positivity)
  have width : (m:ℝ) ≤ 18*u := by unfold m; push_cast; linarith
  have hd : (dim m:ℝ) ≤ 74*u := by unfold dim; push_cast; linarith
  have hr : (r:ℝ) ≤ 1185*u^2 := by
    have a : (r:ℝ) < 16*(dim m:ℝ)*u+1 := Nat.ceil_lt_add_one (by positivity)
    linarith [mul_le_mul_of_nonneg_right hd pu.le,one_le_pow₀ (n := 2) hu]
  have us : u ≤ u^2 := by nlinarith
  have p : ((dim m+(r+2*s):ℕ):ℝ) ≤ 2048*u^2 := by push_cast; linarith
  refine ⟨h,r,m,rfl,desc_ratio pe le rfl lh lr,?_,?_,copies_bound pe le hu hd p⟩
  · push_cast; linarith
  push_cast; linarith

#print axioms desc_ratio
#print axioms copies_bound
#print axioms parameters

end LampDimension.Routes
