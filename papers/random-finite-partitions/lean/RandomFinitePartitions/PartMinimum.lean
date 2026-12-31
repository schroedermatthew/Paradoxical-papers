import RandomFinitePartitions.RowMinimum

/-! # §3.1. Attainment by a probability law on finitely many partitions -/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical unitInterval
noncomputable section
namespace RandomFinitePartitions.Fixed

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {E : Setoid X}

theorem part_minimum (B : Geometry E) (r D : ℕ) (Y : Set X) (f : Y.Finite) :
    LocalParts B r D Y (opt (LocalParts B r D Y)) := by
  let valid (q : Setoid X) := ∀ x ∈ Y, ∀ y ∈ Y, q x y → y ∈ B.W D x
  let code (q : Setoid X) (x y : ↥Y) := q x.val y.val
  let V := {p : ↥Y → ↥Y → Prop // ∃ q, valid q ∧ code q = p}
  let fin : Finite ↥Y := f
  let finV : Finite V := inferInstanceAs (Finite {p : ↥Y → ↥Y → Prop // ∃ q, valid q ∧ code q = p})
  let topV : TopologicalSpace V := ⊥
  let dV : DiscreteTopology V := ⟨rfl⟩
  let mV : MeasurableSpace V := borel V
  let bV : BorelSpace V := ⟨rfl⟩
  let U (x y : ↥Y) := {p : V | ¬ p.val x y}
  have clopen (x y) : IsClopen (U x y) := ⟨isClosed_discrete _,isOpen_discrete _⟩
  have cont (x y) : Continuous fun μ : ProbabilityMeasure V => μ.toMeasure.real (U x y) := by
    have h := (clopen x y).continuous_indicator (continuous_const (y := (1:ℝ)))
    have m := ProbabilityMeasure.continuous_integral_of_continuous_of_compactSpace h
    simpa only [integral_indicator (clopen x y).isOpen.measurableSet,setIntegral_const,
      smul_eq_mul,mul_one] using m
  let P (t : ℝ × ProbabilityMeasure V) := 0 ≤ t.1 ∧ ∀ x : ↥Y, ∀ y : ↥Y,
    ∀ _ : y.val ∈ B.W r x.val, t.2.toMeasure.real (U x y) ≤ t.1
  apply minimum ⟨1,restrict_parts B r D Y _ (singletons B r D)⟩ (fun _ h => h.1) P
  · refine closed_and (isClosed_le continuous_const continuous_fst)
      (closed_all fun x => closed_all fun y => ?_)
    by_cases h : y.val ∈ B.W r x.val
    · simp only [h,forall_true_left]
      exact isClosed_le ((cont _ _).comp continuous_snd) continuous_fst
    simp [h]
  intro t
  constructor
  · rintro ⟨l,a,q,m,d,k⟩
    let w (u : a.Ω) : V := ⟨code (q u),q u,d u,rfl⟩
    have test : Measurable w := by
      apply measurable_to_countable'
      intro p
      have eq : w ⁻¹' {p} = {u | ∀ x y : ↥Y, (q u x.val y.val) = p.val x y} := by
        ext u
        exact ⟨fun h x y => congrFun (congrFun (congrArg Subtype.val
          (show w u = p from h)) x) y,fun h => Subtype.ext (funext fun x => funext (h x))⟩
      rw [eq]
      exact (Measurable.forall fun x => Measurable.forall fun y =>
        (m _ _).eq measurable_const).setOf
    refine ⟨⟨a.μ.map w,(Measure.isProbabilityMeasure_map_iff test.aemeasurable).mpr inferInstance⟩,
      l,fun x y e => ?_⟩
    change (a.μ.map w).real (U x y) ≤ t
    rw [measureReal_def,Measure.map_apply test (clopen x y).isOpen.measurableSet]
    exact k _ x.prop _ y.prop e
  rintro ⟨μ,l,c⟩
  let a : Source := { Ω := V, μ := μ.toMeasure }
  refine ⟨l,a,fun p => p.prop.choose,fun x y => measurable_of_countable _,
    fun p => p.prop.choose_spec.1,?_⟩
  intro x hx y hy e
  have eq : {p : V | ¬ p.prop.choose x y} = U ⟨x,hx⟩ ⟨y,hy⟩ := by
    ext p
    change (¬ code p.prop.choose ⟨x,hx⟩ ⟨y,hy⟩) ↔ ¬ p.val ⟨x,hx⟩ ⟨y,hy⟩
    rw [p.prop.choose_spec.2]
  change μ.toMeasure.real {p : V | ¬ p.prop.choose x y} ≤ t
  rw [eq]
  exact c _ _ e

#print axioms row_minimum
#print axioms part_minimum

end RandomFinitePartitions.Fixed
