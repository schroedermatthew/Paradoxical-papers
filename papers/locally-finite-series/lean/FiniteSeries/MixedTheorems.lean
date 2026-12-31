import FiniteSeries.Examples
import FiniteSeries.Candidates

/-! # Propositions about the cyclic and Heisenberg extensions with all the quotient tests -/

noncomputable section
namespace FiniteSeries.Model
open Set DihedralGroup Lamps
open scoped Classical Pointwise commutatorElement
open SemidirectProduct
variable {Q : Type} [Group Q] (χ : Q →* Multiplicative ℤ)


/-- The common obstruction in Proposition 5 and Corollary 6. -/
theorem excludes (q : Q) (u : (χ q).toAdd = 1) : Rows.ExcludesTests (group χ) := by
  apply Rows.excludes (sites χ q u)
  intro S f sub
  exact locally_finite χ S f (fun _ h => le_kernel χ (sub h))

/-- Proposition 5. The explicit cyclic example, including the alternatives in §5.1. -/
theorem proposition5 (X : Type) [MulAction (group cyclic) X] [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableConstSMul (group cyclic) X] :
    Group.FG (group cyclic) ∧ Hyperfinite (group cyclic) X ∧
    (∀ H : Subgroup (group cyclic), H.FiniteIndex → ¬ Group.IsSolvable H) ∧
    Rows.ExcludesTests (group cyclic) ∧ ¬ Paint.Slow ⊥ (Kernel cyclic) := by
  obtain ⟨f,h,v,l⟩ := cyclic_case X
  exact ⟨f,h,v,excludes cyclic (Multiplicative.ofAdd 1) rfl,l⟩

/-- Corollary 6. A concrete witness for which every locally finite kernel
also rules out a virtually abelian quotient. -/
theorem corollary6 (X : Type) [MulAction (group horizontal) X] [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableConstSMul (group horizontal) X] :
    Group.FG (group horizontal) ∧ Hyperfinite (group horizontal) X ∧
    (∀ H : Subgroup (group horizontal), H.FiniteIndex → ¬ Group.IsSolvable H) ∧
    Rows.ExcludesTests (group horizontal) ∧ (¬ Paint.Slow ⊥ (Kernel horizontal)) ∧
    ∀ (P : Type) [Group P] (π : group horizontal →* P), LocallyFinite π →
      ∀ H : Subgroup P, H.FiniteIndex → ¬ (∀ a ∈ H, ∀ b ∈ H, a*b = b*a) := by
  obtain ⟨f,⟨h,v,l⟩,e⟩ := heisenberg_case X
  exact ⟨f,h,v,excludes horizontal Heisenberg.u rfl,l,e⟩

#print axioms proposition5
#print axioms corollary6

end FiniteSeries.Model
