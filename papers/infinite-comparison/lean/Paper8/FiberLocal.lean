import Paper8.FiberMinimal
import Paper8.FiberSplit

/-! §8.6. Comparison on compact sets with a countable family of
zero-dimensional models. The minimal case of [LMW26, Theorem B] is
isolated here and proved in FiberMinimalComparison. -/

open Set TopologicalSpace MeasureTheory
namespace Paper8.Fiber

def LMWMinimal (G : Type) [Group G] : Prop :=
  ∀ (Z : Type) [MetricSpace Z] [CompactSpace Z] [Nonempty Z]
    [ZeroDimensionalSpace Z] [MulAction G Z] [ContinuousConstSMul G Z]
    [MeasurableSpace Z] [BorelSpace Z],
    MulAction.IsMinimal G Z → TopologicallyAmenable G Z → NoInvariantProbability G Z →
      ∀ U : Set Z, IsOpen U → U.Nonempty → Compares G U

variable {G X : Type} [Group G] [MetricSpace X] [MulAction G X]
    [ContinuousConstSMul G X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {C V R : Set X}

theorem Model.local_block (M : Model G X) (hm : MulAction.IsMinimal G X)
    (ha : TopologicallyAmenable G X) (hn : NoInvariantProbability G X)
    (lmw : LMWMinimal G) (hr : IsOpen R) (hne : R.Nonempty) (sub : R ⊆ V) :
    Block G id id {x | M.single x} V R := by
  obtain ⟨N,hmin,single⟩ := M.minimal hm
  let : Nonempty N.space := N.onto.nonempty
  let : MeasurableSpace N.space := borel N.space
  let : BorelSpace N.space := ⟨rfl⟩
  obtain ⟨J,fj,U,g,op,cov,into,sep⟩ := lmw N.space hmin (N.amenable ha)
    (N.no_prob hn) (N.proj ⁻¹' R) (hr.preimage N.continuous) (hne.preimage N.onto)
  refine ⟨J,fj,fun j => descend N.proj (U j),g,fun j =>
    open_descend N.continuous (op j),?_,?_,?_⟩
  · intro x hx
    obtain ⟨z,hz⟩ := N.onto x
    obtain ⟨j,hj⟩ := cov z
    exact ⟨j,descends hj hz (single x hx)⟩
  · intro j x hx
    obtain ⟨z,hz⟩ := N.onto x
    have h : N.proj (g j • z) ∈ R := into j z (whole hx hz)
    rw [N.equiv,hz] at h
    exact ⟨sub h,h⟩
  · intro i j x y hx hy eq
    obtain ⟨z,hz⟩ := N.onto (g i • x)
    exact sep i j _ _ (N.move_whole _ hx hz)
      (N.move_whole _ hy (hz.trans eq)) (by rw [smul_inv_smul,smul_inv_smul])

theorem local_of_models [CompactSpace X] (hm : MulAction.IsMinimal G X)
    (ha : TopologicallyAmenable G X) (hn : NoInvariantProbability G X)
    (lmw : LMWMinimal G) (hc : IsCompact C) (models : Modeled G C)
    (hv : IsOpen V) (hne : V.Nonempty) : ComparesOn G C V := by
  let : Infinite X := hn.infinite
  obtain ⟨I,ci,M,cov⟩ := models
  obtain ⟨R,hr,sep⟩ := split I hm hv hne
  simpa only [image_id] using assemble continuous_id hv
    (fun i => {x | (M i).single x}) R hc cov sep
    (fun i => (M i).local_block hm ha hn lmw (hr i).1 (hr i).2.1 (hr i).2.2)

end Paper8.Fiber
