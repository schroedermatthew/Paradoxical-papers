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
    [∀ j, (N j).Normal] (down : ∀ j, N (j+1) ≤ N j) (bot : N n = ⊥)
    (a : ∀ H : Subgroup (Γ ⧸ N 0), Group.FG H → HasSeries H)
    (tract : ∀ j < n, Tractable ((N j).map (QuotientGroup.mk' (N (j+1))))) : AllRegular Γ := by
  have : Countable (Γ ⧸ N 0) := (QuotientGroup.mk'_surjective (N 0)).countable
  exact chain n N bot down (fun j hj => (tractable_iff _).mp (tract j hj))
    ((condA_iff _).mp a).central

/-! ### Actions -/

variable {G X : Type} [Group G] [Countable G] [MulAction G X] [MeasurableSpace X]
  [StandardBorelSpace X] [MeasurableConstSMul G X]

/-- **Theorem 1.** -/
theorem theorem1 (N : Subgroup G) [N.Normal] (solvable : Group.IsSolvable N)
    (loc : LocalHirsch (G ⧸ N)) : Hyperfinite G X := solvable_by_hirsch N solvable loc

/-- **Theorem 2.** The hypotheses `a` and `b` are (a) and (b). -/
theorem theorem2 (n : ℕ) (N : ℕ → Subgroup G) [∀ j, (N j).Normal] (down : ∀ j, N (j+1) ≤ N j)
    (bot : N n = ⊥) (a : CondA (G ⧸ N 0)) (b : ∀ j < n, FCGroup (Factor (N (j+1)) (N j)) ∨
      (LocallyFiniteGroup (Factor (N (j+1)) (N j)) ∧
        SlowSeries ((N j).map (QuotientGroup.mk' (N (j+1)))))) : Hyperfinite G X :=
  finite_classes n N bot down ((condA_iff _).mp a) fun j hj => (b j hj).imp (fc_iff _ _).mp
    fun h => (mild_iff _).mpr ⟨(locallyFinite_factor _ _).mp h.1,h.2⟩

omit [Countable G] in
/-- **Corollary 31.** `IteratedWreath G` says that `G` is a group `A₁ ≀ (A₂ ≀ (⋯ ≀ (A_m ≀ Q)⋯))`.
Here `Q` is a countable group that satisfies condition (a), and each `A_i` is countable, and
solvable or locally finite. -/
theorem corollary31 (wreath : IteratedWreath G) : Hyperfinite G X := wreath.hyperfinite

/-- Condition (a) for the group `Q` in these wreath products. -/
theorem iteratedWreath_base (Q : Type) [Group Q] [Countable Q] (a : CondA Q) : IteratedWreath Q :=
  .base Q ((condA_iff Q).mp a)

end PolycyclicQuotients.Printed
