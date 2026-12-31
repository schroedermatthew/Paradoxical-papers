import Mathlib.Algebra.Order.Floor.Div
import Paper5.Geometry
import Paper5.ChargeSeparation

/-! # Consequences of Theorem A -/

namespace Paper5
open TopologicalSpace
variable {Γ X : Type*} [Group Γ] [TopologicalSpace X] [MulAction Γ X]
  [ContinuousConstSMul Γ X] [CompactSpace X]

/-- The analytic and equidecomposition parts of A(d). The premise is
the comparison conclusion of the groupoid result cited in §2.3. -/
theorem twoCopies_of_comparison [T2Space X] [ZeroDimensionalSpace X]
    (hc : Comparison Γ X) (h : ¬HasInvariantProbability Γ X) : TwoCopies Γ X := by
  obtain ⟨_,hf,hp⟩ := positive_of_no_probability h
  exact comparison_of_positive hc hf hp

theorem HasInvariantProbability.infinite (h : HasInvariantProbability Γ X) :
    period Γ X = 0 := by
  obtain ⟨ν,_⟩ := h.positiveCharge
  exact ν.toCharge.infinite_period

/-- The least positive stack doubling by clopen pieces, §1.1. -/
theorem first_doubling (hk : 0 < period Γ X) :
    ∃ q, IsLeast {s | Changes Γ X s} q ∧
      IsLeast {n : ℕ | 1 ≤ n ∧ Equidecomp Γ X n (n+n)} (period Γ X * (q ⌈/⌉ period Γ X)) := by
  obtain ⟨q,hq,h⟩ := theoremA_b hk
  have hp : 1 ≤ q := hq.1.1
  have eq (n : ℕ) (hn : 1 ≤ n) :
      Equidecomp Γ X n (n+n) ↔ q ≤ n ∧ period Γ X ∣ n := by
    rw [h n (n+n) hn (by omega) (by omega)]
    simp only [Nat.cast_add, add_sub_cancel_left, Int.natCast_dvd_natCast]
    exact ⟨fun e => ⟨e.1,e.2.2⟩,fun e => ⟨e.1,by omega,e.2⟩⟩
  have ht : q ≤ period Γ X * (q ⌈/⌉ period Γ X) := (ceilDiv_le_iff_le_mul hk).mp le_rfl
  refine ⟨q,hq,⟨hp.trans ht,(eq _ (hp.trans ht)).mpr ⟨ht,dvd_mul_right _ _⟩⟩,?_⟩
  rintro n ⟨hn,en⟩
  obtain ⟨l,a,rfl⟩ := (eq n hn).mp en
  exact Nat.mul_le_mul_left _ ((ceilDiv_le_iff_le_mul hk).mpr l)

end Paper5
