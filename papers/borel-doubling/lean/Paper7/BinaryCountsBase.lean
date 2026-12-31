import Paper7.ShortCapacity
import Paper7.ShortCountsBase

/-!
# Paper 7, §15.5. Counts after the exchanges

On an opposed edge the forward and backward traversals consist of a
single first step and a single last step. In particular the net flow is
zero on such an edge. The numerical mark below records the case in
which a middle arrival must continue along an opposed edge.
-/

noncomputable section
open Paper7.Threshold
namespace Paper7.TreeGame

variable {f : X 2 → X 2}

structure Clean (D : ShortData f False) : Prop where
  first_moves : ∀ x, Short.receives D.F x ≤ Short.sends D.M x
  middle_moves : ∀ x, Short.receives D.M x ≤ Short.sends D.L x
  opposed : ∀ i x, (star x).has i →
    0 < D.F i x + D.M i x + D.L i x →
    0 < D.F i (turn i x) + D.M i (turn i x) + D.L i (turn i x) →
    ((D.F i x = 1 ∧ D.M i x = 0 ∧ D.L i x = 0 ∧
      D.F i (turn i x) = 0 ∧ D.M i (turn i x) = 0 ∧ D.L i (turn i x) = 1) ∨
     (D.F i x = 0 ∧ D.M i x = 0 ∧ D.L i x = 1 ∧
      D.F i (turn i x) = 1 ∧ D.M i (turn i x) = 0 ∧ D.L i (turn i x) = 0))

def ShortData.BinaryMarked (D : ShortData f False) (x : X 2) : Prop :=
  ∃ i ∈ (star x).inc, ∃ j ∈ (star x).inc, i ≠ j ∧
    0 < D.p i x ∧ 0 < D.p j x ∧ 0 < D.L i (turn i x) ∧ 0 < D.M j (turn j x) ∧
    ∀ c ∈ (star x).out, 0 < D.p c (turn c x) → D.L c x = 0

end Paper7.TreeGame
