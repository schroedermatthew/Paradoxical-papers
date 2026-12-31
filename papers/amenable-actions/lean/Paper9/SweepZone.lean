import Paper9.SweepUniform
import Paper9.SweepSettle

/-! A single finite list of fixed-point frontiers suffices. Put
them in a clopen set of small mass for all invariant probabilities. -/
open Set TopologicalSpace MeasureTheory Filter
open scoped Classical Pointwise Topology
noncomputable section
namespace Paper9.Tower.Sweep
variable {X G : Type} [Group G] [MetricSpace X] [MulAction G X] [MeasurableSpace X]
    {T S D : Finset G} {η : ℝ}

variable [CompactSpace X] [TotallyDisconnectedSpace X] [ContinuousConstSMul G X] [BorelSpace X]

lemma zone (b : Boundary G X) (T F : Finset G) (a : 0 < η) :
    ∃ U : Set X, IsClopen U ∧ (∀ x ∈ Uᶜ, Regular T F x) ∧
      ∀ μ : Measure X, IsProbabilityMeasure μ → SMulInvariantMeasure G X μ → μ.real U < η := by
  let Z (g : G) := {x : X | g • x = x}
  let E := F⁻¹ * (T*F)
  let W := ⋃ g ∈ E, frontier (Z g)
  have c : IsClosed W := isClosed_biUnion_finset fun _ _ => isClosed_frontier
  have n (μ : Measure X) (p : IsProbabilityMeasure μ) (i : SMulInvariantMeasure G X μ) :
      μ W = 0 := measure_biUnion_null_iff E.countable_toSet |>.mpr fun g _ => b μ p i g
  obtain ⟨U,u,w,z⟩ := uniform_null c n a
  refine ⟨U,u,?_,z⟩
  intro x hx
  apply (eventually_all_finset _).mpr
  intro g hg
  apply (eventually_all_finset _).mpr
  intro h hh
  apply (eventually_all_finset _).mpr
  intro t ht
  let k := h⁻¹ * (t*g)
  have m : k ∈ E := Finset.mem_mul.mpr ⟨h⁻¹,Finset.mem_inv.mpr (by simpa),_,
    Finset.mem_mul.mpr ⟨_,ht,_,hg,rfl⟩,rfl⟩
  have outside : x ∉ frontier (Z k) := fun e => hx (w (mem_iUnion₂.mpr ⟨k,m,e⟩))
  have test (y : X) : y ∈ Z k ↔ (t*g) • y = h • y := by
    simp only [Z,mem_ofPred_eq,k,mul_smul,inv_smul_eq_iff]
  by_cases e : x ∈ Z k
  · have l : x ∈ interior (Z k) := by
      by_contra ne
      exact outside ⟨subset_closure e,ne⟩
    filter_upwards [mem_interior_iff_mem_nhds.mp l] with y hy
    exact iff_of_true ((test _).mp e) ((test _).mp hy)
  have cl : IsClosed (Z k) := isClosed_eq (continuous_const_smul k) continuous_id
  filter_upwards [cl.isOpen_compl.mem_nhds e] with y hy
  exact iff_of_false (mt (test _).mpr e) (mt (test _).mpr hy)

end Paper9.Tower.Sweep
