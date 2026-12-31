import FiniteSeries.MixedTheorems

/-! # §6.2. Specialization to the two defining quotient maps -/

noncomputable section
namespace FiniteSeries.Model
open Paint
open scoped Classical Pointwise

/-- The quotient condition for both native projections is inhabited.
In particular no choice of generators rescues the ball test. -/
theorem defining_quotient {Q : Type} [Group Q] [Group.IsNilpotent Q]
    (χ : Q →* Multiplicative ℤ) (q : Q) (u : (χ q).toAdd = 1)
    (S : Alphabet (group χ)) (g : Generates S) :
    ¬ Ratio (fun n => (↑(short S (Kernel χ) n) : Set (group χ)).ncard) :=
  (excludes χ q u Q (proj χ) (locally_finite χ) (.inl (fun V => Growth.nilpotent V)) S g).1

theorem cyclic_test (S : Alphabet (group cyclic)) (g : Generates S) :
    ¬ Ratio (fun n => (↑(short S (Kernel cyclic) n) : Set (group cyclic)).ncard) :=
  defining_quotient cyclic (Multiplicative.ofAdd 1) rfl S g

theorem heisenberg_test (S : Alphabet (group horizontal)) (g : Generates S) :
    ¬ Ratio (fun n => (↑(short S (Kernel horizontal) n) : Set (group horizontal)).ncard) :=
  defining_quotient horizontal Heisenberg.u rfl S g

#print axioms cyclic_test
#print axioms heisenberg_test

end FiniteSeries.Model
