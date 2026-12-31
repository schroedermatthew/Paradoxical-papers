import LampDimension.Normalize
import LampDimension.Tour
import LampDimension.LinearLower

/-! # §5.1. The ordinary group profile has linear growth -/
open LampSpeed.Phase Finset
open scoped Classical
noncomputable section
namespace LampDimension.Strip
open Bernoulli
variable {s : ℕ} {x y : W} {a : Fam s}

theorem sep (pos : 0 < s) (a : Fam s) :
    Separated s {x | allowed a x} (Setoid.ker (tag a)) := by
  intro x hx g hg hy
  change allowed a (g*x) at hy
  have sp : (0:ℤ) < s := by omega
  have step : |(g*x).height - x.height| ≤ (s:ℤ) := by
    rw [mul_height,add_sub_cancel_right,abs_le]
    exact short_height hg
  have eq : row s x = row s (g*x) := same sp step (hx.1.trans hy.1.symm)
  change tag a x = tag a (g*x)
  refine Prod.ext eq (funext fun j => ?_)
  have e := effect pos x g hg eq j
  by_cases hj : inside s j
  · simp only [tag,hj,ite_true]
    exact connected sp (by omega) (by omega) (by omega) (hx.2 j hj) (hy.2 j hj) e.1
  · simpa only [tag,hj,ite_false] using (e.2 hj).symm

def L (s : ℕ) := (v s + 1)*s
def diameter (s : ℕ) := v s*L s + 10*s

theorem edits (pos : 0 < s) (eq : tag a x = tag a y) :
    short (v s*L s+8*s) (bottom s y*(bottom s x)⁻¹) := by
  have e : row s x = row s y := congrArg Prod.fst eq
  have he : (bottom s x).height = (bottom s y).height := by
    simp [bottom,mul_height,T,delta,e]
  let g := bottom s y*(bottom s x)⁻¹
  obtain ⟨hz,hs⟩ := equal_height he
  have lamp (j : ℤ) : |g.lamps j| ≤ (L s:ℤ) ∧ (¬ inside s j → g.lamps j = 0) := by
    have h := congrFun (congrArg Prod.snd eq) j
    change |(bottom s y*(bottom s x)⁻¹).lamps j| ≤ _ ∧ (¬ inside s j →
      (bottom s y*(bottom s x)⁻¹).lamps j = 0)
    rw [hs,sub_apply]
    by_cases hj : inside s j
    · simp only [tag,hj,ite_true] at h
      refine ⟨?_,fun n => (n hj).elim⟩
      unfold L
      rw [Nat.cast_mul]
      exact width (by omega) (by omega) h
    simp only [tag,hj,ite_false] at h
    simp [h]
  have trip := tour (m := 2*s) g hz (fun j outside =>
    (lamp j).2 (by unfold inside; omega))
  refine short_mono trip ?_
  have b : ∑ i ∈ range (2*(2*s)+1), (g.lamps (-(↑(2*s:ℕ):ℤ)+i)).natAbs ≤
      ∑ _i ∈ range (2*(2*s)+1), L s := by
    refine sum_le_sum fun i _ => ?_
    have t := abs_le.mp (lamp (-(↑(2*s:ℕ):ℤ)+i)).1
    omega
  rw [sum_const,card_range,smul_eq_mul,show 2*(2*s)+1 = v s by unfold v; omega] at b
  rw [show 2*(2*s)+1 = v s by unfold v; omega]
  omega

theorem cost (pos : 0 < s) (eq : tag a x = tag a y) :
    short (diameter s) (y*x⁻¹) := by
  have near (z : W) : short s (bottom s z*z⁻¹) := by
    rw [bottom,mul_inv_cancel_right]
    exact short_T (delta_small pos z).1 (delta_small pos z).2
  have h := short_mul (short_inverse (near y)) (short_mul (edits pos eq) (near x))
  rw [mul_inv_rev,inv_inv,mul_assoc,mul_assoc,inv_mul_cancel_left,inv_mul_cancel_left] at h
  exact short_mono h (by unfold diameter; omega)

def ordinary (pos : 0 < s) : Cover s (diameter s) W (Fam s) :=
  Cover.restrict (fun a => {x | allowed a x}) (fun a => Setoid.ker (tag a))
    (common s) (sep pos) (by
      intro a x _ y _ eq
      rw [Nat.floor_natCast]
      exact ⟨y*x⁻¹,cost pos (a := a) (x := x) (y := y) eq,inv_mul_cancel_right _ _⟩)

theorem ordinary_profile (pos : 0 < s) :
    (Nonempty (Cover s (diameter s) W (Fam s)) ∧ Fintype.card (Fam s) = 8*s+4) ∧
    ∀ {ι : Type} [Fintype ι] {D : ℝ}, Cover s D W ι → (s+2)/3+1 ≤ Fintype.card ι := by
  refine ⟨⟨⟨ordinary pos⟩,by simp [Fam,v]; omega⟩,?_⟩
  intro ι _ D c
  exact theoremB_count (1:W) (fun g h => by simpa using h) c

end LampDimension.Strip
