import Paper9.SweepDefs

/-! Level sets and disjoint patches for a finite translated shape. -/
open Set TopologicalSpace MeasureTheory Filter
open scoped Classical Pointwise Topology
noncomputable section
namespace Paper9.Tower.Sweep
variable {X G : Type} [Group G] [MetricSpace X] [MulAction G X] [MeasurableSpace X]
    {T S D : Finset G} {η : ℝ}

variable {U V : Set X}

def pile (S : Finset G) (U : Set X) := ⋃ g ∈ S, ((g⁻¹ • ·) ⁻¹' U)

def Apart (S : Finset G) (U : Set X) := ∀ g ∈ S, ∀ h ∈ S,
  ∀ x ∈ U, ∀ y ∈ U, g • x = h • y → g = h

omit [MetricSpace X] [MeasurableSpace X] in
lemma in_pile {x : X} : x ∈ pile S U ↔ ∃ g ∈ S, ∃ y ∈ U, g • y = x := by
  constructor
  · intro e
    obtain ⟨g,m,h⟩ := mem_iUnion₂.mp e
    exact ⟨g,m,_,h,smul_inv_smul _ _⟩
  rintro ⟨g,m,y,h,rfl⟩
  exact mem_iUnion₂.mpr ⟨g,m,by simpa using h⟩

variable [ContinuousConstSMul G X]

omit [MeasurableSpace X] in
lemma pile_cl (S : Finset G) (u : IsClopen U) : IsClopen (pile S U) :=
  isClopen_biUnion_finset fun _ _ => u.preimage (continuous_const_smul _)

omit [MeasurableSpace X] in
lemma on_pile (u : IsClopen U) (a : Apart S U) :
    ∃ f : X → G, IsLocallyConstant f ∧ ∀ g ∈ S, ∀ x ∈ U, f (g • x) = g⁻¹ := by
  let r (x : X) (g : ↥S) := g.val⁻¹ • x ∈ U
  let j (p : ↥S → Prop) := if e : ∃ g, p g then e.choose.val⁻¹ else (1 : G)
  refine ⟨j ∘ r,(Cut.vector r (fun _ => (Cut.test u).comp_continuous
    (continuous_const_smul _))).comp j,?_⟩
  intro g m x h
  have e : ∃ k, r (g • x) k := ⟨⟨g,m⟩,by simpa [r]⟩
  have eq := a e.choose.val e.choose.property g m _ e.choose_spec x h (smul_inv_smul _ _)
  simp only [Function.comp_apply,j,dite_eq_left e,eq]

variable [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]

omit [ContinuousConstSMul G X] [IsProbabilityMeasure μ] in
lemma pile_le (S : Finset G) (u : IsClopen U) :
    μ.real (pile S U) ≤ S.card * μ.real U := by
  refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
  simp only [measureReal_def,SMulInvariantMeasure.measure_preimage_smul _ u.2.measurableSet,
    Finset.sum_const,nsmul_eq_mul]

lemma pile_eq (u : IsClopen U) (a : Apart S U) :
    μ.real (pile S U) = S.card * μ.real U := by
  have dis : (S : Set G).PairwiseDisjoint (fun g => ((g⁻¹ • ·) ⁻¹' U)) := by
    apply pairwiseDisjoint_iff.mpr
    rintro g m h n ⟨x,k,l⟩
    exact a g m h n _ k _ l ((smul_inv_smul _ _).trans (smul_inv_smul _ _).symm)
  rw [pile,measureReal_biUnion_finset dis
    (fun g _ => (u.preimage (continuous_const_smul g⁻¹)).2.measurableSet)]
  simp only [measureReal_def,SMulInvariantMeasure.measure_preimage_smul _ u.2.measurableSet,
    Finset.sum_const,nsmul_eq_mul]

end Paper9.Tower.Sweep
