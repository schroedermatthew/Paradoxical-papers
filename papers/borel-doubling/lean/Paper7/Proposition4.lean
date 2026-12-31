import Paper7.SparseTagged
import Paper7.SparseTopology
import Paper7.SparseStep

/-! # Paper 7, §13.3. Proposition 4 for both actions

Regularity gives clopen supports for the generator swaps on the tagged
space. The sparse clopen construction supplies the case of the category
matching theorem used in the manuscript.
-/

open scoped Paper7.Sparse
noncomputable section
open Set Function Classical SimpleGraph
open Paper7.Arrays.Example (Γ T)
open Paper7.Threshold Paper7.TreeGame Paper7.Exceptional
namespace Paper7.Comeager

variable {V : Type} [TopologicalSpace V] [MeasurableSpace V]

/-- Borel matching off meagre sets for two copies versus one. -/
theorem matching_of_regular [PolishSpace V] [ZeroDimensionalSpace V] [BorelSpace V] {n q : ℕ}
    [MulAction (Γ n) V] [ContinuousConstSMul (Γ n) V]
    (part : RegularPart n q V) (hq : 5 ≤ q) : Matching n V := by
  obtain ⟨Z,inv,gd,_,small,h⟩ := part
  let := gd.polishSpace
  let := action Z inv
  let : ContinuousConstSMul (Γ n) Z :=
    ⟨fun g => ((continuous_const_smul g).comp continuous_subtypeVal).subtype_mk _⟩
  obtain ⟨forest,finite,regular⟩ := h
  obtain ⟨C,expand,restrict⟩ := Sparse.tagged forest regular hq
  obtain ⟨R,hr,step,left,right,hp,hs⟩ := restrict (C.full_of_expansion expand)
  refine ⟨Z,gd,small,inv,R,hr,?_,left,right,hp,hs⟩
  intro c x y e
  obtain ⟨i,hi⟩ := read_edge (step c x y e).symm
  exact ⟨i,congrArg Subtype.val hi⟩

/-- Proposition 4. Each action doubles by single generators on an invariant
comeager Gδ. Its dense meagre Fσ complement detects every positive radius. -/
theorem proposition4 {n : ℕ} (hn : 2 ≤ n) :
    Proposition4 n (X n) ∧ Proposition4 n (T n) := by
  let := Arrays.Example.countable n
  let : MetricSpace (X n) := TopologicalSpace.metrizableSpaceMetric _
  let : MetricSpace (T n) := TopologicalSpace.metrizableSpaceMetric _
  obtain ⟨x,y⟩ := regular_parts hn
  exact ⟨rooted hn (matching_of_regular x (by omega)),
    arrays hn (matching_of_regular y (by omega))⟩

end Paper7.Comeager
