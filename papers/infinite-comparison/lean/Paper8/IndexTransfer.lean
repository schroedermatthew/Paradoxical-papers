import Paper8.MinimalComponent
import Paper8.IndexMeasure
import Paper8.ComponentLift
import Paper8.RestrictAmenable

/-! §4.3. Transfer the comparison conclusion from a finite-index
subgroup to the ambient group, including all the dynamical hypotheses. -/

namespace Paper8

def ComparisonProperty (G : Type) [Group G] : Prop :=
  ∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [Nonempty X] [MulAction G X] [ContinuousConstSMul G X],
    MulAction.IsMinimal G X → TopologicallyAmenable G X → NoInvariantProbability G X →
    ∀ V : Set X, IsOpen V → V.Nonempty → Compares G V

theorem finiteIndex_comparison {G : Type} [Group G] (H : Subgroup G) [H.FiniteIndex]
    (sub : ComparisonProperty H) : ComparisonProperty G := by
  intro X _ _ _ _ _ _ _ hm ha hn V hv hne
  obtain ⟨P,hp,ne,inv,hits,F,cov⟩ := minimal_component H hm
  let Y : SubMulAction H X := ⟨P,fun h _ => inv h _⟩
  let : CompactSpace Y := isCompact_iff_compactSpace.mp hp.isClosed.isCompact
  let : Nonempty Y := ⟨⟨ne.choose,ne.choose_spec⟩⟩
  let : ContinuousConstSMul H Y := ⟨fun h =>
    ((continuous_const_smul h.val).comp (continuous_subtypeVal (p := fun x => x ∈ P))).subtype_mk
      (fun x => inv h _ x.property)⟩
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let e : Y → X := Subtype.val
  have hc : Continuous e := continuous_subtypeVal
  have hop : IsOpenMap e := hp.isOpen.isOpenMap_subtypeVal
  have he (h : H) (y : Y) : e (h • y) = (h:G) • e y := rfl
  have hmin : MulAction.IsMinimal H Y := by
    apply (minimal_iff_hits H Y).mpr
    intro x W hw hwne
    obtain ⟨y,hy⟩ := hwne
    obtain ⟨h,z,hz,eq⟩ := hits (e x) x.property (e '' W) (hop _ hw)
      ⟨e y,y.property,y,hy,rfl⟩
    exact ⟨h, (show z = h • x from Subtype.ext eq) ▸ hz⟩
  have amen := (ha.subgroup H).factorDomain e hc he
  have noProb := NoInvariantProbability.component H hn e hc he
  let : Infinite Y := noProb.infinite
  have cover (x : X) : ∃ g : F, ∃ y : Y, g.val • e y = x := by
    obtain ⟨g,hg,hx⟩ := cov x
    exact ⟨⟨g,hg⟩,⟨g⁻¹ • x,hx⟩,smul_inv_smul g x⟩
  exact lift_component H hm hmin e hc hop Subtype.val_injective he F cover
    (sub Y hmin amen noProb) hv hne

end Paper8
