import Paper8.ExampleEnds
import Paper8.ExampleDynamics

/-! §10.1. Each pair of opposite edge directions must carry total
probability at least one. The two pairs are disjoint. -/

open MeasureTheory Paper8.Plane
namespace Paper8.Ends

instance : MeasurableSpace Space := borel Space
instance : BorelSpace Space := ⟨rfl⟩

def side (i : Fin 2) (b : Bool) := {x : Space | dir x 1 = (i,b)}

theorem measurable_side (i : Fin 2) (b : Bool) : MeasurableSet (side i b) :=
  ((local_dir 1).isOpen_fiber (i,b)).measurableSet

theorem no_invariant : NoInvariantProbability Q Space := by
  rintro ⟨μ,hp,hi⟩
  let D (i : Fin 2) := side i true ∪ side i false
  have m (i : Fin 2) : MeasurableSet (D i) :=
    (measurable_side _ _).union (measurable_side _ _)
  have full (i : Fin 2) : 1 ≤ μ (D i) := by
    let g := step (i,true)
    have cover : Set.univ ⊆ side i true ∪ (fun x : Space => g⁻¹ • x) ⁻¹' side i false := by
      intro x _
      have h := edge x 1 (i,true)
      rw [one_mul] at h
      rcases h with h|h
      · exact Or.inl h
      · right
        change dir (g⁻¹ • x) 1 = (i,false)
        rw [translate,inv_inv,mul_one]
        exact h
    have hd : Disjoint (side i true) (side i false) := by
      apply Set.disjoint_left.mpr
      simp [side]
      grind
    unfold D
    rw [measure_union hd (measurable_side _ _)]
    have h := (measure_mono (μ := μ) cover).trans (measure_union_le _ _)
    rwa [measure_univ, measure_preimage_smul] at h
  have d : Disjoint (D 0) (D 1) := by
    apply Set.disjoint_left.mpr
    simp [D,side]
    grind
  have h := (add_le_add (full 0) (full 1)).trans_eq (measure_union d (m 1)).symm
  exact (by norm_num : ¬ (1:ENNReal) + 1 ≤ 1) (h.trans prob_le_one)

end Paper8.Ends
