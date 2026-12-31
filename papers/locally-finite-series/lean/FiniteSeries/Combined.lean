import FiniteSeries.FC
import FiniteSeries.Virtual

/-! # §§1–4. The two normal-series criteria for arbitrary Borel actions -/

noncomputable section
namespace FiniteSeries
open Set
open scoped Classical Pointwise
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

open Paint

variable {Q : Type} [Group Q] {π : G →* Q}
variable {ι : Type*} [LinearOrder ι] [OrderBot ι] [OrderTop ι] [WellFoundedLT ι]
variable {L : ι → Subgroup G}

omit [WellFoundedLT ι] in
theorem Series.fc (s : Series π L) (loc : LocallyFinite π)
    (fc : ∀ i j, i ⋖ j → @FC G _ (L i) (L j) (s.norm i)) :
    ∀ i j, i ⋖ j → Slow (L i) (L j) := by
  intro i j h
  have := s.norm i
  have := s.norm j
  exact fc_slow loc (s.le j) (fc i j h)

variable [Countable G] [StandardBorelSpace X] [MeasurableConstSMul G X]

/-- Theorem 2. The quotient has locally virtually nilpotent
finitely generated subgroups, and (1) is in its integer tower form. -/
theorem theorem2_full (loc : LocallyFinite π) (vn : LocalVN Q) (s : Series π L)
    (slow : ∀ i j, i ⋖ j → Slow (L i) (L j)) :
    Hyperfinite G X ∧ ∀ (S : Alphabet G) (b : ℕ), S.words.Polynomial π b →
      S.words.Overlap X (5^(b+1)) :=
  theorem2 loc s slow (polynomial π vn)

/-- Theorem 1. Conjugacy is computed in the factor itself. -/
theorem theorem1 (loc : LocallyFinite π) (vn : LocalVN Q) (s : Series π L)
    (fc : ∀ i j, i ⋖ j → @FC G _ (L i) (L j) (s.norm i)) :
    Hyperfinite G X :=
  (theorem2_full loc vn s (s.fc loc fc)).1

end FiniteSeries

#print axioms FiniteSeries.Paint.initial
#print axioms FiniteSeries.Paint.reduce
#print axioms FiniteSeries.Paint.descend
#print axioms FiniteSeries.Paint.successor
#print axioms FiniteSeries.lemma3
#print axioms FiniteSeries.Series.uniform
#print axioms FiniteSeries.theorem2_partition
#print axioms FiniteSeries.theorem2_abelian
#print axioms FiniteSeries.Paint.fc_slow
#print axioms FiniteSeries.Growth.nilpotent
#print axioms FiniteSeries.Growth.virtual
#print axioms FiniteSeries.polynomial
#print axioms FiniteSeries.theorem2_full
#print axioms FiniteSeries.theorem1
