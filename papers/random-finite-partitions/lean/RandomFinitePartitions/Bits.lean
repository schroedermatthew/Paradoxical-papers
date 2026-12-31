import RandomFinitePartitions.Compact
import Mathlib.Probability.Kernel.Representation
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! # §2.2. A stream of fair bits on the unit interval -/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical
noncomputable section
namespace RandomFinitePartitions.Coupling

open scoped unitInterval
open Topology

namespace Coins

def point (u : I) : ℝ := if u = 1 then 0 else (u:ℝ)
def code (n : ℕ) (u : I) : ℕ := ⌊(2:ℝ)^n * point u⌋₊
def bit (u : I) (n : ℕ) := decide (code (n+1) u % 2 = 1)

theorem bounds (u : I) : 0 ≤ point u ∧ point u < 1 := by
  by_cases e : u = 1
  · simp [point,e]
  have h : (u:ℝ) ≠ 1 := fun k => e (Subtype.ext k)
  exact ⟨by rw [point,ite_eq_right e]; exact u.prop.1,
    by rw [point,ite_eq_right e]; exact lt_of_le_of_ne u.prop.2 h⟩

theorem below (n : ℕ) (u : I) : code n u < 2^n := by
  apply (Nat.floor_lt (mul_nonneg (by positivity) (bounds u).1)).mpr
  push_cast
  exact mul_lt_of_lt_one_right (by positivity) (bounds u).2

theorem cell (n : ℕ) (u : I) (j : ℕ) : code n u = j ↔
    (j:ℝ) / 2^n ≤ point u ∧ point u < (j+1 : ℝ) / 2^n := by
  have p : (0:ℝ) < 2^n := by positivity
  rw [code,Nat.floor_eq_iff (mul_nonneg p.le (bounds _).1),
    div_le_iff₀ p,lt_div_iff₀ p,mul_comm (point u)]

theorem measurable_code (n : ℕ) : Measurable (code n) := by
  have m : Measurable point :=
    Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const measurable_subtypeVal
  apply measurable_to_countable'
  intro j
  change MeasurableSet {u | code n u = j}
  simp_rw [cell]
  exact (measurableSet_le measurable_const m).inter (measurableSet_lt m measurable_const)

theorem measurable_bit (n : ℕ) : Measurable fun u => bit u n :=
  (measurable_of_countable fun j : ℕ => decide (j % 2 = 1)).comp (measurable_code _)

theorem almost : ∀ᵐ u : I ∂volume, u ≠ 1 := by
  rw [ae_iff]
  simp only [not_not,ofPred_eq_eq_singleton]
  exact measure_singleton _

theorem cell_volume (n j : ℕ) (h : j < 2^n) :
    volume.real {u : I | code n u = j} = 1 / 2^n := by
  have p : (0:ℝ) < 2^n := by positivity
  have b : (j:ℝ)+1 ≤ 2^n := by exact_mod_cast h
  let l : I := ⟨(j:ℝ) / 2^n,by exact ⟨by positivity,(div_le_one p).mpr (by linarith)⟩⟩
  let r : I := ⟨((j:ℝ)+1) / 2^n,by exact ⟨by positivity,(div_le_one p).mpr b⟩⟩
  have ae : {u : I | code n u = j} =ᵐ[volume] Ico l r := by
    filter_upwards [almost] with u e
    rw [cell,point,ite_eq_right e]
    exact Iff.rfl
  rw [measureReal_congr ae,measureReal_def,unitInterval.volume_Ico]
  change (ENNReal.ofReal (((j:ℝ)+1)/2^n - (j:ℝ)/2^n)).toReal = _
  rw [← sub_div,add_sub_cancel_left,ENNReal.toReal_ofReal (by positivity)]

theorem split (n : ℕ) (u : I) :
    code (n+1) u = 2 * code n u + (if bit u n then 1 else 0) := by
  have a := (Nat.floor_eq_iff (mul_nonneg (by positivity : (0:ℝ) ≤ 2^n)
    (bounds u).1)).mp (show ⌊(2:ℝ)^n * point u⌋₊ = code n u from rfl)
  have b := (Nat.floor_eq_iff (mul_nonneg (by positivity : (0:ℝ) ≤ 2^(n+1))
    (bounds u).1)).mp (show ⌊(2:ℝ)^(n+1) * point u⌋₊ = code (n+1) u from rfl)
  rw [pow_succ',mul_assoc] at b
  have l : 2 * code n u < code (n+1) u + 1 := by
    exact_mod_cast (show (2:ℝ)*code n u < (code (n+1) u:ℝ) + 1 by linarith)
  have g : code (n+1) u < 2 * code n u + 2 := by
    exact_mod_cast (show (code (n+1) u:ℝ) < 2 * code n u + 2 by linarith)
  simp only [bit,decide_eq_true_eq]
  split_ifs <;> omega

theorem prefix_code (b : ℕ → Bool) (n : ℕ) :
    ∃ j < 2^n, ∀ u, (∀ i < n, bit u i = b i) ↔ code n u = j := by
  induction n with
  | zero =>
    refine ⟨0,by simp,fun u => ?_⟩
    have := below 0 u
    simp at this
    simp [this]
  | succ n ih =>
    obtain ⟨j,h,t⟩ := ih
    refine ⟨2*j + (if b n then 1 else 0),?_,fun u => ?_⟩
    · rw [pow_succ']
      split <;> omega
    rw [show (∀ i < n+1, bit u i = b i) ↔ (∀ i < n, bit u i = b i) ∧ bit u n = b n from
      ⟨fun q => ⟨fun i a => q i (by omega),q n (by omega)⟩,fun q i a =>
        if e : i = n then e.symm ▸ q.2 else q.1 i (by omega)⟩,t,split]
    cases a : bit u n <;> cases g : b n <;> simp <;> omega

theorem fair (b : ℕ → Bool) (n : ℕ) :
    volume.real {u : I | ∀ i < n, bit u i = b i} = 1 / 2^n := by
  obtain ⟨j,h,e⟩ := prefix_code b n
  simp_rw [e]
  exact cell_volume _ _ h

end Coins
end RandomFinitePartitions.Coupling
