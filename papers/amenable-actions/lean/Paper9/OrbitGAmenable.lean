import Paper9.OrbitGUniform
import Paper9.TowerCompare
import Paper9.SweepCapture

/-! The amenable case of Lemma 29. -/

open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
noncomputable section
namespace Paper9.OrbitG

variable {G X : Type} [Group G] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousConstSMul G X] [CompactSpace X] [TotallyDisconnectedSpace X]

omit [CompactSpace X] [TotallyDisconnectedSpace X] [BorelSpace X] in
theorem boundary (free : FreeAE G X) : Tower.Boundary G X := by
  intro μ hp hi g
  by_cases e : g = 1
  · simp [e]
  refine measure_mono_null ?_ (free μ hp hi g e)
  exact (isClosed_eq (continuous_const_smul g) continuous_id).frontier_subset

variable [Countable G]

theorem comparison (a : Amenable G) : Comparison G X := by
  intro A B ca cb h
  obtain ⟨p⟩ := Tower.strict_comparison a A B ca cb (fun μ hp hi =>
    (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr (h μ hp hi))
  let f (x : X) := if x ∈ A then (p.step 0 x).1 • x else x
  refine ⟨f,?_,?_,?_,?_⟩
  · intro x
    by_cases hx : x ∈ A
    · refine ⟨(p.step 0 x).1,?_⟩
      filter_upwards [ca.2.mem_nhds hx,(p.lc 0).eventually_eq x]
        with z hz eq
      change p.step 0 z = p.step 0 x at eq
      simp [f,hz,eq]
    · refine ⟨1,?_⟩
      filter_upwards [ca.1.isOpen_compl.mem_nhds hx] with z hz
      simp [f,show z ∉ A from hz]
  · intro x hx
    simpa [f,hx] using p.into 0 x hx
  · intro x hx y hy e
    exact (p.inj 0 0 x y hx hy (Subsingleton.elim _ _) (by simpa [f,hx,hy] using e)).2
  · intro x hx
    simp [f,hx]

theorem uniform_amenable [Nonempty X] (a : Amenable G) (free : FreeAE G X) :
    TowerApprox G X := lemma29 (Tower.lemma17 a (boundary free)) (comparison a) free

end Paper9.OrbitG
