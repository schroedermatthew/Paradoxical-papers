import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Separation.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Discrete

/-! # §7.6. Two independent north–south elements for the free group

The prefix substitutions 0w ↦ 00w, 10w ↦ 01w, 11w ↦ 1w give the
first homeomorphism. Changing the first bit conjugates it to another
one with a disjoint pair of poles.
-/

open Function Set Filter Topology
namespace Paper7.Poles
abbrev Bits := ℕ → Bool

def push (a : Bool) (x : Bits) : Bits
  | 0 => a
  | n+1 => x n

def drop (x : Bits) : Bits := fun n => x (n+1)
def point (b : Bool) : Bits := fun _ => b
def exchange (x : Bits) : Bits := push (!x 0) (drop x)
def step (a : Bool) (x : Bits) : Bits :=
  if x 0 = a then push a x else
  if x 1 = a then push a (push (!a) (drop (drop x))) else drop x

@[simp] theorem drop_push (a : Bool) (x : Bits) : drop (push a x) = x := rfl
@[simp] theorem front (a : Bool) (x : Bits) : push a x 0 = a := rfl
@[simp] theorem second (a : Bool) (x : Bits) : push a x 1 = x 0 := rfl

theorem eta (x : Bits) : push (x 0) (drop x) = x := by
  funext i
  cases i <;> rfl

theorem undo (a : Bool) (x : Bits) : step (!a) (step a x) = x := by
  have d : x = push (x 0) (push (x 1) (drop (drop x))) := by
    have t := eta (drop x)
    change push (x 1) _ = drop x at t
    rw [t,eta]
  rw [d]
  generalize x 0 = b
  generalize x 1 = c
  cases a <;> cases b <;> cases c <;> simp [step]

theorem continuous_push (f : Bits → Bool) (g : Bits → Bits)
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => push (f x) (g x)) := by
  apply continuous_pi
  rintro (_|i)
  · exact hf
  · exact (continuous_apply i).comp hg

theorem cd : Continuous drop := continuous_pi (fun i => continuous_apply (i+1))

theorem continuous_step (a : Bool) : Continuous (step a) := by
  have cl (n : ℕ) : IsClopen {x : Bits | x n = a} :=
    (isClopen_discrete ({a} : Set Bool)).preimage (continuous_apply n)
  unfold step
  refine Continuous.if (fun x hx => ?_) (continuous_push _ _ continuous_const continuous_id) ?_
  · simp [(cl 0).frontier_eq] at hx
  refine Continuous.if (fun x hx => ?_) (continuous_push _ _ continuous_const
    (continuous_push _ _ continuous_const (cd.comp cd))) cd
  simp [(cl 1).frontier_eq] at hx

theorem exchange_twice (x : Bits) : exchange (exchange x) = x := by
  simp [exchange,eta]

theorem ce : Continuous exchange :=
  continuous_push _ _ ((continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply 0)) cd

def switch : Bits ≃ₜ Bits :=
  ⟨⟨exchange,exchange,exchange_twice,exchange_twice⟩,ce,ce⟩

def shift : Bits ≃ₜ Bits :=
  ⟨⟨step false,step true,undo false,undo true⟩,continuous_step _,continuous_step _⟩

end Paper7.Poles
