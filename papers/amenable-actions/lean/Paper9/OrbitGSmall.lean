import Paper9.OrbitGSimulates
import Paper9.StabilizerBoundary

/-! The free point on a reduced component forces almost-everywhere
freeness of the normal subgroup for each stage-invariant probability. -/

open Set MeasureTheory
open scoped Classical Pointwise
noncomputable section
namespace Paper9.OrbitG
open Embed

variable {G X : Type} [Group G] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousConstSMul G X] [Countable G]

def slice (M : Subgroup G) (x : X) := M ⊓ MulAction.stabilizer G x

omit [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [ContinuousConstSMul G X]
  [Countable G] in
theorem slice_smul (M : Subgroup G) [M.Normal] (g : G) (x : X) :
    slice M (g • x) = MulAut.conj g • slice M x := by
  unfold slice
  rw [Subgroup.smul_inf,Subgroup.Normal.conj_smul_eq_self]
  exact congrArg (M ⊓ ·) (MulAction.stabilizer_smul_eq_stabilizer_map_conj g x)

omit [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [ContinuousConstSMul G X] in
theorem slices (M : Subgroup G) (p : VirtuallyPolycyclic M) :
    (Set.range (slice M (X := X))).Countable := by
  have := p.countable
  refine (Set.countable_range (fun N : Subgroup M => N.map M.subtype)).mono ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨_,Subgroup.map_subgroupOf_eq_of_le (show slice M x ≤ M from inf_le_left)⟩

theorem slice_meas (M H : Subgroup G) : MeasurableSet {x : X | slice M x = H} := by
  have eq : {x : X | slice M x = H} = ⋂ g : G, {x : X | g ∈ slice M x ↔ g ∈ H} := by
    ext x
    rw [mem_iInter]
    exact ⟨fun e g => by change g ∈ slice M x ↔ g ∈ H; rw [show slice M x = H from e],fun h => Subgroup.ext h⟩
  rw [eq]
  apply MeasurableSet.iInter
  intro g
  have h : MeasurableSet {x : X | g • x = x} :=
    (isClosed_eq (continuous_const_smul g) (continuous_id (X := X))).measurableSet
  by_cases eg : g ∈ M
  · by_cases eh : g ∈ H
    · simpa only [slice,Subgroup.mem_inf,eg,true_and,MulAction.mem_stabilizer_iff,eh,iff_true] using h
    simpa only [slice,Subgroup.mem_inf,eg,true_and,MulAction.mem_stabilizer_iff,eh,
      iff_false,Set.compl_ofPred] using h.compl
  by_cases eh : g ∈ H <;> simp [slice,eg,eh]

def FullConj (M D : Subgroup G) :=
  ∀ g : G, ∃ d ∈ D, ∀ u ∈ M, g * u * g⁻¹ = d * u * d⁻¹

theorem slice_atom (M : Subgroup G) [M.Normal] (D : Subgroup G) (c : FullConj M D)
    (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure D X μ] (x : X)
    (h : μ {y | slice M y = slice M x} ≠ 0) : (conjugates (slice M x)).Finite := by
  let A (H : Subgroup G) := {y : X | slice M y = H}
  refine finite_incidence (μ := μ) (A := A) h (slice_meas M) ?_
    (Filter.Eventually.of_forall fun y => (finite_singleton (slice M y)).subset
      (fun _ e => Eq.symm e))
  rintro _ ⟨g,rfl⟩
  obtain ⟨d,hd,eq⟩ := c g
  have e : MulAut.conj g • slice M x = MulAut.conj d • slice M x := by
    change Subgroup.map _ _ = Subgroup.map _ _
    apply le_antisymm
    · rintro _ ⟨u,hu,rfl⟩
      exact ⟨u,hu,(eq _ hu.1).symm⟩
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨u,hu,eq _ hu.1⟩
  dsimp only
  rw [e,← measure_preimage_smul μ (⟨d,hd⟩ : D)]
  congr 1
  ext y
  change slice M (d • y) = MulAut.conj d • slice M x ↔ slice M y = slice M x
  rw [slice_smul]
  exact (MulAction.injective (MulAut.conj d)).eq_iff

theorem stage_small (hm : MulAction.IsMinimal G X)
    (M : Subgroup G) [M.Normal] (p : VirtuallyPolycyclic M)
    (x₀ : X) (free : ∀ g ∈ M, g • x₀ = x₀ → g = 1)
    (D : Subgroup G) [M.IsFiniteRelIndex D] (c : FullConj M D) : Small D X := by
  intro μ hp hi
  let bad := {H ∈ range (slice M (X := X)) | μ {x : X | slice M x = H} = 0}
  have null : μ (⋃ H ∈ bad, {x : X | slice M x = H}) = 0 :=
    (measure_biUnion_null_iff ((slices M p).mono (show bad ⊆ _ from fun _ h => h.1))).mpr
      fun _ h => h.2
  rw [ae_iff]
  apply measure_mono_null _ null
  intro x hx
  refine mem_iUnion₂.mpr ⟨slice M x,⟨mem_range_self x,?_⟩,rfl⟩
  by_contra nz
  have f := slice_atom M D c μ x nz
  have z : IsClosed (⋃ K ∈ conjugates (slice M x), fixedGroup K (X := X)) :=
    f.isClosed_biUnion fun _ _ => fixed_closed _
  have sub : MulAction.orbit G x ⊆ ⋃ K ∈ conjugates (slice M x), fixedGroup K := by
    rintro _ ⟨g,rfl⟩
    refine mem_iUnion₂.mpr ⟨_,mem_range_self g,?_⟩
    change MulAut.conj g • slice M x ≤ MulAction.stabilizer G (g • x)
    rw [← slice_smul]
    exact inf_le_right
  obtain ⟨_,⟨g,rfl⟩,ok⟩ := mem_iUnion₂.mp (z.closure_subset
    (closure_mono sub ((hm.dense_orbit x) x₀)))
  apply hx
  apply finite_stab (H := M.subgroupOf D)
  intro u hu e
  have hu' : u.val ∈ slice M x := ⟨hu,e⟩
  have a : MulAut.conj g u.val ∈ MulAut.conj g • slice M x := ⟨_,hu',rfl⟩
  have b : MulAut.conj g u.val ∈ M := Subgroup.Normal.conj_mem _ hu'.1 _
  apply Subtype.ext
  exact (MulAut.conj g).injective ((free _ b (ok a)).trans (map_one _).symm)

end Paper9.OrbitG
