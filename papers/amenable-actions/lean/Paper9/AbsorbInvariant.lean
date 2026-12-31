import Paper9.AbsorbCharts
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! §6. Invariance under countably many covering charts is equivalent
to invariance under all Borel injections with graph in the relation. -/

open Set MeasureTheory
namespace Paper9.Absorb
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {R : X → X → Prop} {μ : Measure X}

lemma Invariant.image (hi : Invariant R μ) {h : X ≃ₜ X} (m : ∀ x, R x (h x))
    {D : Set X} (hd : MeasurableSet D) : μ (h '' D) = μ D := by
  rw [image_eq_range]
  exact hi D hd _ (h.continuous.measurable.comp measurable_subtypeVal)
    (h.injective.comp Subtype.val_injective) (fun x => m x)

lemma image_map {h : X ≃ₜ X} (inv : μ.map h = μ) {D : Set X} (hd : MeasurableSet D) :
    μ (h '' D) = μ D := by
  have e := congrArg (fun ν : Measure X => ν (h '' D)) inv
  change μ.map h (h '' D) = μ (h '' D) at e
  rw [Measure.map_apply h.continuous.measurable (h.measurableEmbedding.measurableSet_image' hd),
    Set.preimage_image_eq _ h.injective] at e
  exact e.symm

variable [CompactSpace X]

lemma invariant_charts [Nonempty X] (hr : Equivalence R)
    {F : Set (X ≃ₜ X)} (cnt : F.Countable) (cover : ∀ x y, R x y → ∃ h ∈ F, h x = y)
    (inv : ∀ h ∈ F, μ.map h = μ) : Invariant R μ := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨h,hh,_⟩ := cover _ _ (hr.refl x₀)
  obtain ⟨g,rfl⟩ := cnt.exists_eq_range ⟨h,hh⟩
  intro D hd f mf fi mv
  let U (n : ℕ) := {x : D | f x = g n x}
  have mu (n) : MeasurableSet (U n) :=
    measurableSet_eq_fun mf ((g n).continuous.measurable.comp measurable_subtypeVal)
  let P := disjointed U
  have cov : ⋃ i, P i = univ := by
    rw [show P = disjointed U from rfl,iUnion_disjointed]
    apply eq_univ_of_forall
    intro x
    obtain ⟨_,⟨n,rfl⟩,e⟩ := cover _ _ (mv x)
    exact mem_iUnion.mpr ⟨n,e.symm⟩
  have dis (k : D → X) (ik : Function.Injective k) :
      Pairwise (Function.onFun Disjoint fun i => k '' P i) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact Set.disjoint_left.mp (disjoint_disjointed U ne) hx (ik e ▸ hy)
  have md (i) : MeasurableSet (Subtype.val '' P i) :=
    (MeasurableEmbedding.subtypeVal hd).measurableSet_image' (MeasurableSet.disjointed mu i)
  have img (i) : f '' P i = g i '' (Subtype.val '' P i) := by
    rw [image_image]
    exact Set.EqOn.image_eq fun _ hx => disjointed_le U i hx
  have mt (i) : MeasurableSet (f '' P i) :=
    (img i).symm ▸ (g i).measurableEmbedding.measurableSet_image' (md i)
  have e (i) : μ (f '' P i) = μ (Subtype.val '' P i) := by
    rw [img]
    exact image_map (inv _ (mem_range_self i)) (md i)
  have a := measure_iUnion (μ := μ) (dis f fi) mt
  have b := measure_iUnion (μ := μ) (dis Subtype.val Subtype.val_injective) md
  rw [← image_iUnion,cov,image_univ] at a
  rw [← image_iUnion,cov,image_univ,Subtype.range_coe] at b
  exact a.trans ((tsum_congr e).trans b.symm)

lemma sat_null (hr : MinimalAF R) (hi : Invariant R μ)
    {C : Set X} (hc : IsClosed C) (n : μ C = 0) : μ (sat R C) = 0 := by
  obtain ⟨A⟩ := exhaustion hr.af
  obtain ⟨F,cnt,m,cov⟩ := countable_charts A
  have each (h : X ≃ₜ X) (hh : h ∈ F) : μ (h '' C) = 0 := by
    obtain ⟨k,hk⟩ := m h hh
    exact (hi.image (fun x => A.sub k (hk x)) hc.measurableSet).trans n
  refine measure_mono_null ?_ (measure_biUnion_null_iff cnt |>.mpr each)
  rintro x ⟨y,hy,r⟩
  obtain ⟨h,hh,e⟩ := cov _ _ (hr.eqv.symm r)
  exact mem_iUnion₂.mpr ⟨h,hh,y,hy,e⟩

end Paper9.Absorb
