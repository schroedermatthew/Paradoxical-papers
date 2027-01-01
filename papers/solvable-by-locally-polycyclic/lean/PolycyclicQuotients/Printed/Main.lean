import PolycyclicQuotients.Induction
import PolycyclicQuotients.Printed.Introduction

/-! # The main theorems

Theorems 1 and 2 and Theorem 30. A chain `N 0 ≥ N 1 ≥ ⋯ ≥ N n = 1` is a decreasing sequence of
subgroups with `N n = 1`. So it goes on with `N j = 1` for `j > n`. -/

noncomputable section
namespace PolycyclicQuotients.Printed
open FiniteSeries FiniteSeries.Paint Factors
open scoped Classical Pointwise

/-! ### Records -/

/-- **Theorem 30.** -/
theorem theorem30 (Γ : Type) [Group Γ] [Countable Γ] (n : ℕ) (N : ℕ → Subgroup Γ)
    [∀ j, (N j).Normal] (down : ∀ j, N (j+1) ≤ N j) (bot : N n = ⊥) (loc : LocalPoly (Γ ⧸ N 0))
    (fac : ∀ j < n, (∀ a b : Factor (N (j+1)) (N j), a*b = b*a) ∨
      (LocallyFiniteGroup (Factor (N (j+1)) (N j)) ∧ FCGroup (Factor (N (j+1)) (N j)))) :
    AllRegular Γ :=
  chain n Γ N bot down (fun j hj => (basic_iff _ _).mpr (fac j hj)) loc

/-! ### Actions -/

variable {G X : Type} [Group G] [Countable G] [MulAction G X] [MeasurableSpace X]
  [StandardBorelSpace X] [MeasurableConstSMul G X]

/-- **Theorem 1.** -/
theorem theorem1 (N : Subgroup G) [N.Normal] (solvable : Group.IsSolvable N)
    (loc : LocalPoly (G ⧸ N)) : Hyperfinite G X := solvable_by_local N solvable loc

variable (n : ℕ) (N : ℕ → Subgroup G) [∀ j, (N j).Normal] (down : ∀ j, N (j+1) ≤ N j)
  (bot : N n = ⊥)
include down bot

/-- **Theorem 2.** The hypotheses `a`, `b` and `c` are (a), (b) and (c). -/
theorem theorem2 (a : LocalPoly (G ⧸ N 0)) (b : ∀ j, j+2 ≤ n → FCGroup (Factor (N (j+1)) (N j)))
    (c : 1 ≤ n → FCGroup (N (n-1)) ∨ (LocallyFiniteGroup (N (n-1)) ∧ SlowSeries (N (n-1)))) :
    Hyperfinite G X := by
  refine finite_classes n N bot down a fun j hj => ?_
  rcases Nat.lt_or_ge (j+1) n with h|h
  · exact Or.inl ((fc_iff _ _).mp (b j h))
  · obtain rfl : n = j+1 := by omega
    rcases c (by omega) with fc|mild
    · exact Or.inl ((fc_iff _ _).mp (fc_quotient fc _))
    · exact Or.inr ⟨rfl,(mild_iff _).mpr mild⟩

/-- **Theorem 2**, free actions. -/
theorem theorem2_free (free : ∀ (g : G) (x : X), g • x = x → g = 1)
    (a : LocalHirsch (G ⧸ N 0))
    (fac : ∀ j < n, FCGroup (Factor (N (j+1)) (N j)) ∨
      (LocallyFiniteGroup (Factor (N (j+1)) (N j)) ∧
        SlowSeries ((N j).map (QuotientGroup.mk' (N (j+1)))))) : Hyperfinite G X :=
  free_classes free n N bot down a fun j hj => (fac j hj).imp (fc_iff _ _).mp fun h =>
    (mild_iff _).mpr ⟨(locallyFinite_factor _ _).mp h.1,h.2⟩

end PolycyclicQuotients.Printed
