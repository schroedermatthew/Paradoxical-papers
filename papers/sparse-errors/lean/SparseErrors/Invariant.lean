import SparseErrors.Theorems

/-! # §4.2. The restricted equivalence-relation invariance in the statement -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]


open MeasureTheory

/-- Every Borel bijection between Borel subsets of A that stays in the orbit
relation preserves mass. The given measure on X represents a measure on A
by inclusion. -/
def InvariantOn (G : Type) [Group G] [MulAction G X] (A : Set X) (ν : Measure X) :=
  ∀ D E : Set X, D ⊆ A → E ⊆ A → MeasurableSet D → MeasurableSet E →
    ∀ f : X → X, Measurable f → Set.BijOn f D E →
      (∀ x ∈ D, f x ∈ MulAction.orbit G x) → ν D = ν E

variable [MeasurableConstSMul G X]

theorem InvariantOn.partial {A : Set X} {ν : Measure X} (inv : InvariantOn G A ν)
    (ma : MeasurableSet A) : PartialInvariant G A ν := by
  intro g
  have mi (l : G) : MeasurableSet (inside A l) := ma.inter (ma.preimage (measurable_const_smul l))
  have m : Measurable (fun x : X => g • x) := measurable_const_smul g
  refine ⟨m,?_⟩
  ext B mb
  rw [Measure.map_apply m mb,Measure.restrict_apply (mb.preimage m),Measure.restrict_apply mb]
  apply inv ((fun x => g • x) ⁻¹' B ∩ inside A g) (B ∩ inside A g⁻¹) (fun _ h => h.2.1) (fun _ h => h.2.1)
    ((mb.preimage m).inter (mi g)) (mb.inter (mi g⁻¹)) _ m
  · have b := inside_bij A g
    refine ⟨fun x h => ⟨h.1,b.mapsTo h.2⟩,(MulAction.injective g).injOn,?_⟩
    intro y hy
    obtain ⟨x,hx,eq⟩ := b.surjOn hy.2
    change g • x = y at eq
    exact ⟨x,⟨(show g • x ∈ B from eq.symm ▸ hy.1),hx⟩,eq⟩
  exact fun x _ => MulAction.mem_orbit x g

end SparseErrors
