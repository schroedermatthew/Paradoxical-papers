import FiniteSeries.Comparison
import FiniteSeries.MixedTheorems

/-! # §§5.2 and 6.4. Boundary cases for the comparisons -/

noncomputable section
namespace FiniteSeries
open Set Subgroup
open scoped Classical Pointwise

/-- The virtually nilpotent group itself can be nonsolvable even for
a finite quotient. The finite group A₅ is an example. -/
theorem finite_quotient :
    Finite Lamps.Lamp ∧ Group.IsVirtuallyNilpotent Lamps.Lamp ∧
      ¬ Group.IsSolvable Lamps.Lamp := by
  have := Lamps.simple
  refine ⟨inferInstance,⟨⊥,?_,inferInstance⟩,?_⟩
  · infer_instance
  exact fun s => Lamps.noncommuting (IsSimpleGroup.comm_iff_isSolvable.mpr s)

/-- The quotient in Corollary 6 is itself outside the virtually abelian case. -/
theorem heisenberg_nonabelian (B : Subgroup Heisenberg) [B.FiniteIndex] :
    ¬ (∀ a ∈ B, ∀ b ∈ B, a*b = b*a) := by
  intro h
  obtain ⟨i,p,_,u⟩ := exists_pow_mem_of_index_ne_zero B.index_ne_zero_of_finite Heisenberg.u
  obtain ⟨j,q,_,v⟩ := exists_pow_mem_of_index_ne_zero B.index_ne_zero_of_finite Heisenberg.v
  exact Heisenberg.powers i j p q (h _ u _ v)

/-- A concrete application of the comparison for a finite kernel. -/
theorem finite_rank_example (B : Subgroup Heisenberg) :
    ∃ J : Subgroup B, J.FiniteIndex ∧ Group.IsSolvable J ∧
      ∀ i, FiniteDimensional ℚ (Rational.Space (Subgroup.derivedSeries J i)) := by
  let f := MonoidHom.id Heisenberg
  have e : f.ker = ⊥ := by ext; simp [f]
  have loc : LocallyFinite f := by
    intro S _ m
    rw [e] at m
    exact (Set.finite_singleton _).subset ((Subgroup.closure_le _).mpr m)
  have : Group.IsSolvable f.ker := by rw [e];infer_instance
  exact Rational.comparison loc
    (fun _ => Group.IsNilpotent.isVirtuallyNilpotent inferInstance)
    B (Growth.nil_subgroups B)

#print axioms finite_quotient
#print axioms heisenberg_nonabelian
#print axioms finite_rank_example

end FiniteSeries
