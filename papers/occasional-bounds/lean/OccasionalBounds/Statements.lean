import OccasionalBounds.Balls
import OccasionalBounds.EnumerationAll
import OccasionalBounds.Consequences

/-! # §§1–4. The two theorems and their consequences -/

namespace OccasionalBounds
variable {X : Type} [MeasurableSpace X] {E : Setoid X}

def Hypotheses (E : Setoid X) : Prop :=
  IncreasingUnion E ∨ FiniteSubsets E ∨ ∃ B : Geometry E, BallCondition B

theorem ProductConclusion.bound (h : ProductConclusion E) : ProductBound E := by
  obtain ⟨L,m,b,_⟩ := h
  exact ⟨L,m,b⟩

variable [StandardBorelSpace X] (D : Listing E)
include D in
/-- Theorem B, including sigma compactness in each parameter fiber. -/
theorem theoremB_listed (h : Hypotheses E) : ProductConclusion E := by
  rcases h with inc|fin|⟨B,ball⟩
  · exact increasing_product D inc
  · exact finite_product D fin
  · exact ball_product D B ball

/-- Theorem B as printed, starting with just a countable Borel relation.
No enumeration or choice of transversals is a hypothesis. -/
theorem theoremB (bc : CountableBorel E) (h : Hypotheses E) : ProductConclusion E :=
  theoremB_listed bc.listed.some h

/-- Increasing unions supply their own class enumeration. -/
theorem theoremB_increasing (h : IncreasingUnion E) : ProductConclusion E :=
  theoremB_listed h.listed.some (.inl h)

/-- Ball geometry likewise supplies its own enumeration. -/
theorem theoremB_balls (B : Geometry E) (h : BallCondition B) : ProductConclusion E :=
  theoremB_listed B.listed.some (.inr (.inr ⟨B,h⟩))

/-- Theorem A. One waiting function for all coherent choices and for
the criterion of success at one or more points of every class. -/
theorem theoremA (h : IncreasingUnion E) :
    ∃ L : X → Seq, Measurable L ∧
      (∀ b : X → Seq, Coherent E b → OnDomain E (Sat E (fun x => Beats (b x) (L x)))) ∧
      (Hyperfinite E ↔ ∃ b : X → Seq, Coherent E b ∧
        ∀ x, Sat E (fun y => Beats (b y) (L y)) x) :=
  of_product h.listed.some (theoremB_increasing h).bound

include D in
/-- End of §2. All three hypotheses give the same non-domination criterion. -/
theorem comparison (h : Hypotheses E) :
    (Hyperfinite E ↔ NonDomination E) ∧ (Bounded E ↔ NonDomination E) :=
  ⟨nonDomination_iff D (theoremB_listed D h).bound,bounded_iff D (theoremB_listed D h).bound⟩

/-- The partition versions also need no listing as input. -/
theorem comparison_of_countableBorel (bc : CountableBorel E) (h : Hypotheses E) :
    (Hyperfinite E ↔ NonDomination E) ∧ (Bounded E ↔ NonDomination E) :=
  comparison bc.listed.some h

/-- Corollary 1 for an increasing union. -/
theorem corollary1 (h : IncreasingUnion E) : Hyperfinite E ↔ NonDomination E :=
  (comparison h.listed.some (.inl h)).1

end OccasionalBounds
