import FiniteSeries.Solvable
import FiniteSeries.Ratio
import FiniteSeries.Cosets
import Mathlib.GroupTheory.Finiteness

/-! # §1. Projection onto the actual quotient, with (1) stated by orders -/

noncomputable section
namespace FiniteSeries
open Set
open scoped Classical Pointwise
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

open Paint
namespace Printed

variable {ι : Type*} [LinearOrder ι] [OrderBot ι] [OrderTop ι] [WellFoundedLT ι]
    {N : Subgroup G} [N.Normal] {L : ι → Subgroup G}

theorem local_vn {Q : Type} [Group Q] :
    LocalVN Q ↔ ∀ H : Subgroup Q, Group.FG H → Group.IsVirtuallyNilpotent H := by
  constructor
  · intro h H f
    obtain ⟨S,rfl⟩ := Subgroup.isMulFG_iff.mp f
    exact h S
  exact fun h V => h _ inferInstance

theorem local_ker
    (f : ∀ S : Set G, S.Finite → S ⊆ N → (↑(Subgroup.closure S) : Set G).Finite) :
    LocallyFinite (QuotientGroup.mk' N) := by
  unfold LocallyFinite
  rwa [QuotientGroup.ker_mk']

/-- Theorem 1 with any ordinal interval indexing the given series. -/
theorem theorem1 [Countable G] [StandardBorelSpace X] [MeasurableConstSMul G X]
    (f : ∀ S : Set G, S.Finite → S ⊆ N → (↑(Subgroup.closure S) : Set G).Finite)
    (vn : ∀ H : Subgroup (G ⧸ N), Group.FG H → Group.IsVirtuallyNilpotent H)
    (s : Series (QuotientGroup.mk' N) L)
    (fc : ∀ i j, i ⋖ j → @FC G _ (L i) (L j) (s.norm i)) :
    Hyperfinite G X :=
  FiniteSeries.theorem1 (local_ker f) (local_vn.mpr vn) s fc

/-- Theorem 2 in terms of the actual quotient order. The liminf
thresholds are reciprocal integers. -/
theorem theorem2 [Countable G] [StandardBorelSpace X] [MeasurableConstSMul G X]
    (f : ∀ S : Set G, S.Finite → S ⊆ N → (↑(Subgroup.closure S) : Set G).Finite)
    (vn : ∀ H : Subgroup (G ⧸ N), Group.FG H → Group.IsVirtuallyNilpotent H)
    (s : Series (QuotientGroup.mk' N) L)
    (one : ∀ i j, i ⋖ j → ∀ U : Finset G, (∀ g ∈ U, g ∈ L j) → ∀ S : Alphabet G,
      Ratio (fun n => @orderMod G _ (L i) (s.norm i) (Gen U S n))) :
    Hyperfinite G X ∧ ∀ (S : Alphabet G) (b : ℕ),
      S.words.Polynomial (QuotientGroup.mk' N) b → S.words.Overlap X (5^(b+1)) := by
  apply theorem2_full (local_ker f) (local_vn.mpr vn) s
  intro i j h
  have := s.norm i
  exact (slow_iff (local_ker f) (s.le j) (L i)).mpr (one i j h)

/-- The trivial kernel instantiates the result for all actions of
countable locally virtually nilpotent groups. -/
theorem trivial_kernel [Countable G] [StandardBorelSpace X] [MeasurableConstSMul G X]
    (v : LocalVN G) : Hyperfinite G X := by
  let π := MonoidHom.id G
  have e : π.ker = ⊥ := by ext; simp [π]
  have f : LocallyFinite π := by
    intro S _ h
    rw [e] at h
    exact (Set.finite_singleton 1).subset ((Subgroup.closure_le _).mpr h)
  have : Group.IsSolvable π.ker := by rw [e];infer_instance
  exact theorem1_solvable (π := π) f v

#print axioms theorem1
#print axioms theorem2
#print axioms trivial_kernel

end Printed
end FiniteSeries
