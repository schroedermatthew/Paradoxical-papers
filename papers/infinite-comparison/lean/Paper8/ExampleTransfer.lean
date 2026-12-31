import Paper8.ExampleWalk
import Paper8.ExampleEndsMeasure
import Paper8.ExampleNormal

/-! §10.4. Both solenoid actions project equivariantly to the same
compact free-tree system. The kernel only needs to be solvable. -/

open MeasureTheory Paper8.Sample Paper8.Plane
namespace Paper8.Ends

variable {N Y : Type} [Group N] [TopologicalSpace Y]

theorem projection_amenable (φ : Q →* MulAut N) [MulAction (SemidirectProduct N Q φ) Y]
    [Group.IsSolvable N] (f : Y → Space) (hf : Continuous f)
    (eq : ∀ (g : SemidirectProduct N Q φ) y, f (g • y) = g.right • f y) :
    TopologicallyAmenable (SemidirectProduct N Q φ) Y :=
  (good.semidirect (Approx.solvable N) φ f hf eq).amenable

omit [TopologicalSpace Y] in
theorem projection_no_invariant (φ : Q →* MulAut N) [MulAction (SemidirectProduct N Q φ) Y]
    [MeasurableSpace Y] (f : Y → Space) (hf : Measurable f)
    (eq : ∀ (g : SemidirectProduct N Q φ) y, f (g • y) = g.right • f y) :
    NoInvariantProbability (SemidirectProduct N Q φ) Y := by
  rintro ⟨μ,hp,hi⟩
  refine no_invariant ⟨μ.map f,⟨?_⟩,⟨?_⟩⟩
  · rw [Measure.map_apply hf MeasurableSet.univ,Set.preimage_univ,measure_univ]
  · intro q A hA
    rw [Measure.map_apply hf ((measurable_const_smul _) hA),Measure.map_apply hf hA]
    let g : SemidirectProduct N Q φ := ⟨1,q⟩
    have e : f ⁻¹' ((fun x => q • x) ⁻¹' A) = (fun y => g • y) ⁻¹' (f ⁻¹' A) :=
      Set.ext fun y => by simp only [Set.mem_preimage,eq]; rfl
    rw [e,measure_preimage_smul]

end Paper8.Ends
