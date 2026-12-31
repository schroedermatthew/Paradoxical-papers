import FiniteSeries.Words

/-! # Axioms, nonvacuity and boundary cases -/

#print axioms FiniteSeries.first_piece
#print axioms FiniteSeries.Balls.cover
#print axioms FiniteSeries.Balls.joined_equiv
#print axioms FiniteSeries.Balls.diameter
#print axioms FiniteSeries.Balls.charge
#print axioms FiniteSeries.Balls.step
#print axioms FiniteSeries.finite_failures
#print axioms FiniteSeries.tails
#print axioms FiniteSeries.Sequence.hyperfinite
#print axioms FiniteSeries.Balls.finite_K
#print axioms FiniteSeries.Balls.conjugate_K
#print axioms FiniteSeries.Balls.net
#print axioms FiniteSeries.Balls.doubling
#print axioms FiniteSeries.Balls.Net.collision_of_intersection
#print axioms FiniteSeries.Balls.Net.pack
#print axioms FiniteSeries.Balls.partition_of_uniform
#print axioms FiniteSeries.hyperfinite_of_uniform
#print axioms FiniteSeries.theorem2_of_uniform

namespace FiniteSeries
open scoped Classical

/-- The conditional theorem applies to arbitrary Borel actions of finite
groups with trivial quotient, including actions with stabilizers. -/
example {G X : Type} [Group G] [Finite G] [MulAction G X] [MeasurableSpace X]
    [MeasurableEq X] [MeasurableConstSMul G X] : Hyperfinite G X := by
  let π : G →* Unit := 1
  have loc : LocallyFinite π := fun _ _ _ => Set.toFinite _
  have u (S : Alphabet G) : S.words.Uniform π X := by
    intro k
    let H : Subgroup G := {
      carrier := {g | S.words.inside g}
      one_mem' := ⟨0,S.words.one 0⟩
      mul_mem' := by
        rintro a b ⟨i,hi⟩ ⟨j,hj⟩
        exact ⟨_,S.words.mul hi hj⟩
      inv_mem' := by
        rintro a ⟨_,h⟩
        exact ⟨_,S.words.inv h⟩ }
    refine ⟨1,fun K _ _ _ => ⟨fun _ => 0,H,fun _ => measurable_const,fun _ => Nat.zero_lt_one,
      fun _ _ _ => rfl,Set.toFinite _,fun _ h => h,?_,?_⟩⟩
    · exact fun _ _ => MonoidHom.mem_ker.mpr (Subsingleton.elim ..)
    · exact fun t ht _ _ => ⟨t,⟨k,ht⟩,rfl⟩
  have poly (S : Alphabet G) : S.words.Polynomial π 0 := by
    refine ⟨1,fun n _ => ?_⟩
    simpa using Finset.card_le_univ (S.words.qball π n)
  exact (theorem2_of_uniform π loc u (fun S => ⟨0,poly S⟩)).1

/-- Even on a trivial action a ball must meet at least one cell. -/
example (D : Balls Unit) : ¬ D.Overlap Unit 0 := by
  intro h
  obtain ⟨R,_,_,few⟩ := h 1
  exact (Finset.card_pos.mpr ⟨_,D.cells_mem R 1 ()⟩).not_ge (few ())

/-- Discarding the charge of the output itself loses the conclusion. -/
example : ∃ (p : ℕ → ℕ) (pass : ℕ → Prop), (∀ n, p (n+1) ≤ p n) ∧
    ¬ ∃ m, ∀ n, m ≤ n → pass n :=
  ⟨fun _ => 0,fun _ => False,fun _ => le_rfl,fun ⟨m,h⟩ => h m le_rfl⟩

end FiniteSeries
