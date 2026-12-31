import Paper7.StonePorts

/-! # Stone comparison. Augmenting walks in the three-port graph

A walk of index d follows d choices backwards and ends with one
vacant port of the prescribed bit. A vertex never proposes its own
current port.
-/

open Function Set
namespace Paper7.Stone.Ports
variable {V : Type} [TopologicalSpace V] (P : Ports V)

def Taken (s : V → Option (Fin 3)) (x : V) (i : Fin 3) :=
  P.link x i = true ∧ s (P.dst x i) = some (P.rev x i)

def Way (s : V → Option (Fin 3)) (b : Bool) : ℕ → V → Prop
  | 0, x => ∃ i, s x ≠ some i ∧ ¬ P.Taken s x i ∧ P.bit x i = b
  | d+1, x => ∃ i, s x ≠ some i ∧ P.Taken s x i ∧ Way s b d (P.dst x i)

end Paper7.Stone.Ports