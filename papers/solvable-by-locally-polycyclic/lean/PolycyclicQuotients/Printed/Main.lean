import PolycyclicQuotients.Wreath
import PolycyclicQuotients.Printed.Charts

/-! # The main theorems

Theorems 1 and 2, Theorem 30 and Corollary 31. A chain `N 0 ≥ N 1 ≥ ⋯ ≥ N n = 1` is a decreasing
sequence of subgroups with `N n = 1`. So it goes on with `N j = 1` for `j > n`. -/

noncomputable section
namespace PolycyclicQuotients.Printed
open FiniteSeries FiniteSeries.Paint Factors
open scoped Classical Pointwise

/-! ### Records -/

/-- **Theorem 30.** -/
theorem theorem30 (Γ : Type) [Group Γ] [Countable Γ] (n : ℕ) (N : ℕ → Subgroup Γ)
    [∀ j, (N j).Normal] (down : ∀ j, N (j+1) ≤ N j) (bot : N n = ⊥) (loc : LocalPoly (Γ ⧸ N 0))
    (tract : ∀ j < n, Tractable ((N j).map (QuotientGroup.mk' (N (j+1))))) : AllRegular Γ :=
  chain n Γ N bot down (fun j hj => (tractable_iff _).mp (tract j hj)) loc

/-! ### Actions -/

variable {G X : Type} [Group G] [Countable G] [MulAction G X] [MeasurableSpace X]
  [StandardBorelSpace X] [MeasurableConstSMul G X]

/-- **Theorem 1.** -/
theorem theorem1 (N : Subgroup G) [N.Normal] (solvable : Group.IsSolvable N)
    (loc : LocalPoly (G ⧸ N)) : Hyperfinite G X := solvable_by_local N solvable loc

variable (n : ℕ) (N : ℕ → Subgroup G) [∀ j, (N j).Normal] (down : ∀ j, N (j+1) ≤ N j)
  (bot : N n = ⊥)
include down bot

/-- **Theorem 2.** The hypotheses `a` and `b` are (a) and (b). -/
theorem theorem2 (a : LocalPoly (G ⧸ N 0))
    (b : ∀ j < n, FCGroup (Factor (N (j+1)) (N j)) ∨
      (LocallyFiniteGroup (Factor (N (j+1)) (N j)) ∧
        SlowSeries ((N j).map (QuotientGroup.mk' (N (j+1)))))) : Hyperfinite G X :=
  finite_classes n N bot down a fun j hj => (b j hj).imp (fc_iff _ _).mp fun h =>
    (mild_iff _).mpr ⟨(locallyFinite_factor _ _).mp h.1,h.2⟩

/-- **Theorem 2**, free actions. -/
theorem theorem2_free (free : ∀ (g : G) (x : X), g • x = x → g = 1)
    (a : LocalHirsch (G ⧸ N 0))
    (b : ∀ j < n, FCGroup (Factor (N (j+1)) (N j)) ∨
      (LocallyFiniteGroup (Factor (N (j+1)) (N j)) ∧
        SlowSeries ((N j).map (QuotientGroup.mk' (N (j+1)))))) : Hyperfinite G X :=
  free_classes free n N bot down a fun j hj => (b j hj).imp (fc_iff _ _).mp fun h =>
    (mild_iff _).mpr ⟨(locallyFinite_factor _ _).mp h.1,h.2⟩

omit down bot [Countable G] [∀ j, (N j).Normal] in
/-- **Corollary 31.** `IteratedWreath G` says that `G` is a group `A₁ ≀ (A₂ ≀ (⋯ ≀ (A_m ≀ Q)⋯))`.
Here `Q` is countable and locally virtually polycyclic, and each `A_i` is countable, and solvable or
locally finite. -/
theorem corollary31 (wreath : IteratedWreath G) : Hyperfinite G X := wreath.hyperfinite

end PolycyclicQuotients.Printed
