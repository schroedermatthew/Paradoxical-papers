import LampDimension.Families

/-! # §§3 and 5.1. A closed tour of a centered interval -/
open LampSpeed.Phase Finset
open scoped Classical
noncomputable section
namespace LampDimension
open Bernoulli

/-- End on the last site instead of returning to the first. -/
theorem pass (n : ℕ) (d : ℕ → ℤ) :
    short ((∑ i ∈ range (n+1), (d i).natAbs)+n) (tape (n+1) d * T n) := by
  induction n generalizing d with
  | zero =>
    have inv : T 1 * T (-1) = 1 := by rw [← T_add]; norm_num; rfl
    simpa [tape,inv,show T 0 = 1 from rfl] using
      (digit_cost (z := d 0) (m := (d 0).natAbs) (by simp))
  | succ n ih =>
    have a := digit_cost (z := d 0) (m := (d 0).natAbs) (by simp)
    have b := ih (fun i => d (i+1))
    have t := short_T (r := 1) (s := 1) (by decide) (by decide)
    rw [tape,mul_assoc,mul_assoc,← T_add,show -(1:ℤ)+(↑(n+1:ℕ)) = n by omega,mul_assoc]
    refine short_mono (short_mul a (short_mul t b)) ?_
    rw [sum_range_succ' (fun i => (d i).natAbs) (n+1)]
    omega

/-- Every zero-height configuration supported on [−m,m] costs no more
than the total edit count plus four trips of length m. -/
theorem tour {m : ℕ} (g : W) (hz : g.height = 0)
    (outside : ∀ j : ℤ, j < -(m:ℤ) ∨ (m:ℤ) < j → g.lamps j = 0) :
    short ((∑ i ∈ range (2*m+1), (g.lamps (-(m:ℤ)+i)).natAbs) + 4*m) g := by
  let d := fun i : ℕ => g.lamps (-(m:ℤ)+i)
  have a := short_T (s := m) (r := -(m:ℤ)) le_rfl (by omega)
  have eq : T (-(m:ℤ)) * (tape (2*m+1) d * T (2*m:ℕ)) * T (-(m:ℤ)) = g := by
    apply Lamp.ext
    · ext j
      simp only [mul_lamps,T,add_apply,zero_apply,zero_add,translate_apply,
        Nat.cast_one,one_mul,add_zero,tape_at]
      split
      · unfold d
        congr 1
        omega
      · exact (outside j (by omega)).symm
    simp only [mul_height,T,hz,tape_height]
    omega
  have b := short_mul (short_mul a (pass (2*m) d)) a
  rw [eq] at b
  apply short_mono b
  unfold d
  omega

end LampDimension
