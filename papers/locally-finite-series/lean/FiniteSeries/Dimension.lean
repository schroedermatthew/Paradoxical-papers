import FiniteSeries.Printed

/-! # §§1 and 4.1. Borel asymptotic dimension by bounded monochromatic components -/

noncomputable section
namespace FiniteSeries
open Set Paint
open scoped Classical Pointwise
variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]

namespace Balls

/-- At scale s, d+1 Borel sets partition X and the s-components of the
sets have a common finite diameter bound. The action need not be free. -/
def AsdimLE (D : Balls G) (X : Type) [MulAction G X] [MeasurableSpace X] (d : ℕ) :=
  ∀ s : ℕ, ∃ f : X → Fin (d+1), (∀ i, Measurable fun x => f x = i) ∧
    ∃ R : ℕ, ∀ x y, D.joined s f x y → D.Near R x y

theorem dimension [MeasurableConstSMul G X] [MeasurableEq X]
    (D : Balls G) {m : ℕ} (p : 0 < m) (overlap : D.Overlap X m) :
    D.AsdimLE X (m-1) := by
  intro s
  rw [Nat.sub_add_cancel p]
  obtain ⟨U⟩ := D.cover overlap s
  obtain ⟨f,b,h,_⟩ := first_piece U.U U.meas U.total
  refine ⟨f,b,U.d,?_⟩
  rintro x y ⟨k,w⟩
  have z : f x = f y ∧ U.label (f x) x = U.label (f y) y := by
    induction k generalizing x with
    | zero =>
      change x = y at w
      rw [w]
      exact ⟨rfl,rfl⟩
    | succ k ih =>
      obtain ⟨g,eq,m⟩ := w
      obtain ⟨t,l⟩ := ih _ m
      have keep := U.keep (f x) _ (g.val • x) (h x) (by rw [eq];exact h _) ⟨_,g.prop,rfl⟩
      exact ⟨eq.trans t,keep.trans (by rw [eq];exact l)⟩
  exact U.small (f x) x y (h x) (by rw [z.1];exact h _) (by rw [z.2,z.1])

end Balls

namespace Printed
variable {ι : Type*} [LinearOrder ι] [OrderBot ι] [OrderTop ι] [WellFoundedLT ι]
    {N : Subgroup G} [N.Normal] {L : ι → Subgroup G}

/-- The Borel asymptotic dimension bound in Theorem 2, directly as a
statement about finite Borel partitions with bounded components. -/
theorem theorem2_dimension [Countable G] [StandardBorelSpace X] [MeasurableConstSMul G X]
    (f : ∀ S : Set G, S.Finite → S ⊆ N → (↑(Subgroup.closure S) : Set G).Finite)
    (vn : ∀ H : Subgroup (G ⧸ N), Group.FG H → Group.IsVirtuallyNilpotent H)
    (s : Series (QuotientGroup.mk' N) L)
    (one : ∀ i j, i ⋖ j → ∀ U : Finset G, (∀ g ∈ U, g ∈ L j) → ∀ S : Alphabet G,
      Ratio (fun n => @orderMod G _ (L i) (s.norm i) (Gen U S n)))
    (S : Alphabet G) (b : ℕ) (growth : S.words.Polynomial (QuotientGroup.mk' N) b) :
    S.words.AsdimLE X (5^(b+1)-1) :=
  Balls.dimension _ (pow_pos (by decide) _) ((theorem2 f vn s one).2 S b growth)

#print axioms theorem2_dimension
end Printed
end FiniteSeries
