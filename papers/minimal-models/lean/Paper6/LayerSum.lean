import Mathlib.Algebra.Module.BigOperators
import Paper6.Gcd

/-! # Summing the two copies of each row (§10.4)
A finite index C records the pairs (k,p). Inactive weights contribute zero.
Every copy contributes an integer multiple of its row index. -/
namespace Paper6.Ray
open Paper5
variable {Γ X C : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  [ContinuousConstSMul Γ X] [Fintype C] (K : C → ℕ) [∀ c, NeZero (K c)]

abbrev Layers (K : C → ℕ) := (c : C) × ZMod (K c)

/-- Given (24), constancy on each copy and (11) for its partial flow, the
infinite order of the unit removes it from the resulting equation. -/
theorem layer_sum (inf : period Γ X = 0)
    (r A : Layers K → C(X,ℤ)) (p a : C → ℤ) (z : ℤ)
    (relation : z • (1 : C(X,ℤ)) - ∑ l, A l * r l ∈ differences Γ X)
    (constant : ∀ c i x, r ⟨c,i⟩ x ≠ 0 → A ⟨c,i⟩ x = a c)
    (background : ∀ c, (∑ i, r ⟨c,i⟩) - ((K c : ℤ) * p c) • 1 ∈ differences Γ X) :
    z = ∑ c, a c * (K c * p c) := by
  classical
  have per_copy (c : C) : (∑ i, A ⟨c,i⟩ * r ⟨c,i⟩) -
      (a c * (K c * p c)) • 1 ∈ differences Γ X := by
    have part (i) : A ⟨c,i⟩ * r ⟨c,i⟩ = a c • r ⟨c,i⟩ := by
      ext x
      by_cases hz : r ⟨c,i⟩ x = 0
      · simp [hz]
      · simp [constant c i x hz]
    simp_rw [part]
    rw [← Finset.smul_sum, mul_smul, ← smul_sub]
    exact (differences Γ X).zsmul_mem (background c) _
  have tot := (differences Γ X).sum_mem (t := (Finset.univ : Finset C)) (fun c _ => per_copy c)
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul] at tot
  rw [Fintype.sum_sigma] at relation
  have both := (differences Γ X).add_mem relation tot
  rw [sub_add_sub_cancel, ← sub_smul] at both
  exact sub_eq_zero.mp ((period_zero_iff Γ X).mp inf _ both)

omit [∀ c, NeZero (K c)] in
theorem layer_divides {J : Rows} (rows : ∀ c, ∃ k ∈ J, k.val = K c)
    (p a : C → ℤ) {z : ℤ} (e : z = ∑ c, a c * (K c * p c)) : (rowGcd J : ℤ) ∣ z := by
  rw [e]
  refine Finset.dvd_sum fun c _ => ?_
  obtain ⟨k,hk,h⟩ := rows c
  rw [← h]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
    (Int.natCast_dvd_natCast.mpr (rowGcd_dvd hk)) _) _

end Paper6.Ray
