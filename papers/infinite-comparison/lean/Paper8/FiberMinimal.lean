import Paper8.FiberCase
import Paper8.Invariant
import Paper8.MinimalComponent

/-! §8.6. Pass to a minimal subsystem in each zero-dimensional model.
The projection stays onto and no new fibers acquire two points. -/

open Set TopologicalSpace MeasureTheory
namespace Paper8.Fiber
variable {G X : Type} [Group G] [MetricSpace X] [MulAction G X]

theorem Model.minimal [Nonempty X] (M : Model G X) (hm : MulAction.IsMinimal G X) :
    ∃ N : Model G X, MulAction.IsMinimal G N.space ∧ ∀ x, M.single x → N.single x := by
  let : Nonempty M.space := M.onto.nonempty
  obtain ⟨T,ht,hn,inv,hits⟩ := minimal_closed (X := M.space) (⊤ : Subgroup G)
  let P : SubMulAction G M.space := ⟨T,fun g x hx => inv ⟨g,trivial⟩ x hx⟩
  let : CompactSpace P := isCompact_iff_compactSpace.mp ht.isCompact
  let : ZeroDimensionalSpace P := inferInstance
  let f (p : P) := M.proj p.val
  have hf : Continuous f := M.continuous.comp continuous_subtypeVal
  have he (g : G) (p : P) : f (g • p) = g • f p := M.equiv g p.val
  have onto : Function.Surjective f := by
    obtain ⟨x,hx⟩ := hn
    let p : P := ⟨x,hx⟩
    have sub : MulAction.orbit G (f p) ⊆ range f := by
      rintro _ ⟨g,rfl⟩
      exact ⟨g • p,he g p⟩
    exact range_eq_univ.mp ((isCompact_range hf).isClosed.closure_eq.symm.trans
      ((MulAction.dense_orbit G (f p)).mono sub).closure_eq)
  have hmin : MulAction.IsMinimal G P := by
    apply (minimal_iff_hits G P).mpr
    rintro x U ho ⟨z,hz⟩
    obtain ⟨W,hw,rfl⟩ := isOpen_induced_iff.mp ho
    obtain ⟨g,hg⟩ := hits _ x.property W hw ⟨z.val,z.property,hz⟩
    exact ⟨g.val,hg⟩
  refine ⟨{ space := P, proj := f, continuous := hf, onto := onto, equiv := he },hmin,?_⟩
  intro x hx a ha b hb
  exact Subtype.ext (hx (x := a.val) ha (y := b.val) hb)

variable [MeasurableSpace X] [BorelSpace X] [ContinuousConstSMul G X]

theorem Model.no_prob (M : Model G X) [MeasurableSpace M.space] [BorelSpace M.space]
    (hn : NoInvariantProbability G X) : NoInvariantProbability G M.space := by
  rintro ⟨μ,hprob,hinv⟩
  have hf := M.continuous.measurable
  refine hn ⟨μ.map M.proj,⟨?_⟩,⟨?_⟩⟩
  · rw [Measure.map_apply hf MeasurableSet.univ,preimage_univ,measure_univ]
  · intro g A hA
    have e : M.proj ⁻¹' ((fun x : X => g • x) ⁻¹' A) =
        (fun z => g • z) ⁻¹' (M.proj ⁻¹' A) := by
      ext z
      simp only [mem_preimage,M.equiv]
    rw [Measure.map_apply hf ((measurable_const_smul g) hA),Measure.map_apply hf hA,
      e,measure_preimage_smul]

end Paper8.Fiber
