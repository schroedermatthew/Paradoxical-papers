import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! §2. A write at height h contributes a signed multiple of T h • gen j.
The budget counts writes, with cancellation allowed. -/

namespace LampSpeed.Strip
open LaurentPolynomial Finset

abbrev R := LaurentPolynomial ℤ

noncomputable def rank (N : Type) [AddCommGroup N] [Module R N] : ℕ :=
  Module.finrank R N

variable {N : Type} [AddCommGroup N] [Module R N] {r : ℕ}

def Written (gen : Fin r → N) (a : ℤ) (m L : ℕ) (z : N) : Prop :=
  ∃ w : ℕ → Fin r → ℤ, (∑ i ∈ range m, ∑ j, (w i j).natAbs) ≤ L ∧
    z = ∑ i ∈ range m, ∑ j, w i j • ((T (a + i) : R) • gen j)

namespace Written

theorem zero (gen : Fin r → N) (a : ℤ) (m L : ℕ) : Written gen a m L 0 :=
  ⟨fun _ _ => 0, by simp, by simp⟩

variable {gen : Fin r → N} {a : ℤ} {m L L' : ℕ} {x y : N}

theorem mono (hx : Written gen a m L x) (hl : L ≤ L') : Written gen a m L' x := by
  obtain ⟨w,h,e⟩ := hx
  exact ⟨w,h.trans hl,e⟩

theorem add (hx : Written gen a m L x) (hy : Written gen a m L' y) :
    Written gen a m (L + L') (x + y) := by
  obtain ⟨w,h,rfl⟩ := hx
  obtain ⟨v,k,rfl⟩ := hy
  refine ⟨fun i j => w i j + v i j, ?_, ?_⟩
  · refine le_trans ?_ (Nat.add_le_add h k)
    simp only [← sum_add_distrib]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => Int.natAbs_add_le _ _
  · simp only [add_smul, sum_add_distrib]

theorem single (gen : Fin r → N) (a : ℤ) (m : ℕ) (h : ℤ) (j : Fin r) (t : ℤ)
    (hl : a ≤ h) (hu : h < a + m) :
    Written gen a m t.natAbs (t • ((T h : R) • gen j)) := by
  let d := (h - a).toNat
  have hd : d ∈ range m := mem_range.mpr (by unfold d; omega)
  have he : a + (d : ℤ) = h := by unfold d; omega
  refine ⟨fun i l => if i = d then (if l = j then t else 0) else 0, ?_, ?_⟩
  · rw [sum_eq_single_of_mem d hd]
    · simp [apply_ite Int.natAbs]
    · intro i _ hi; simp [hi]
  · rw [sum_eq_single_of_mem d hd]
    · simp [he]
    · intro i _ hi; simp [hi]

end Written
end LampSpeed.Strip
