import NilpotentQuotients.Terms
import FiniteSeries.Exhaustion

/-! # Section 1: the terms of the two main theorems

The definitions of FC-groups, locally finite groups, factors, the condition (1) and slow series are
in `NilpotentQuotients.Terms`. The theorems below unfold the other terms and prove the remarks on
(1). The theorems themselves are in `Printed/Main.lean`. -/

noncomputable section
namespace NilpotentQuotients.Printed
open FiniteSeries FiniteSeries.Paint
open scoped Classical

/-- The definition of a hyperfinite action. -/
theorem hyperfinite_iff (G X : Type) [Group G] [MulAction G X] [MeasurableSpace X] :
    Hyperfinite G X ↔ ∃ R : ℕ → X → X → Prop, (∀ n, Equivalence (R n)) ∧
      (∀ n, MeasurableSet {z : X × X | R n z.1 z.2}) ∧ (∀ n x, {y | R n x y}.Finite) ∧
      (∀ n x y, R n x y → R (n+1) x y) ∧ ∀ x y, (∃ g : G, g • x = y) ↔ ∃ n, R n x y :=
  ⟨fun ⟨F,fin,up,all⟩ => ⟨fun n => (F n).r,fun n => (F n).iseqv,
      fun n => measurableSet_setOfPred.mpr (F n).test,fin,up,all⟩,
    fun ⟨R,eq,br,fin,up,all⟩ =>
      ⟨fun n => ⟨⟨R n,eq n⟩,measurableSet_setOfPred.mp (br n)⟩,fin,up,all⟩⟩

/-- The definition of a locally virtually nilpotent group. -/
theorem local_iff (Q : Type) [Group Q] : LocalNil Q ↔ ∀ H : Subgroup Q, Group.FG H →
    ∃ K : Subgroup H, Group.IsNilpotent K ∧ K.FiniteIndex := Iff.rfl

/-- The number `E_k(a)` is `tower a k`. -/
theorem tower_iff (a k : ℕ) : tower a 0 = a ∧ tower a (k+1) = 2^tower a k := ⟨rfl,rfl⟩

/-- The number `log* a` is the least `k` with `a ≤ E_k(1)`. -/
theorem star_iff (a : ℕ) : IsLeast {k | a ≤ tower 1 k} (logStar a) :=
  ⟨star_le.mp le_rfl,fun _ => star_le.mpr⟩

variable {G : Type} [Group G]

/-- Condition (1) holds for a factor `M/N` with finite conjugacy classes. Here `M` lies in the
locally finite normal subgroup `L`. -/
theorem condition1_fc (L N M : Subgroup G) [L.Normal] [N.Normal] [M.Normal]
    (loc : LocallyFiniteGroup L) (le : M ≤ L) (fc : FCGroup (Factor N M)) : Growth N M :=
  growth_fc loc le N fc

/-- Condition (1) holds for a factor `M/N` if the orders of the groups in (1) are at most `E_k(i)`
for a number `k` that does not depend on `i`. -/
theorem condition1_bound (N M : Subgroup G) [N.Normal] (h : ∀ C S : Finset G, (∀ u ∈ C, u ∈ M) →
    1 ∈ S → (∀ s ∈ S, s⁻¹ ∈ S) →
    ∃ k, ∀ i, Nat.card ((conjugates C S i).map (QuotientGroup.mk' N)) ≤ tower i k) :
    Growth N M := growth_bound N M h

end NilpotentQuotients.Printed
