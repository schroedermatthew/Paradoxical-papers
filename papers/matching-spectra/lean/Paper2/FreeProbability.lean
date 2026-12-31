import Mathlib.Data.Set.Finite.List
import Mathlib.Logic.Equiv.Bool
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Paper2.RootedCover

/-!
# Invariant probability for the diagonal model

Finite reduced-word balls give finite permutation groups separating each
nonempty reduced word. The generators act by translations on their compact
product. A further two-point permutation coordinate records the bipartition.
-/

noncomputable section

namespace Paper2.Rooted

open MeasureTheory Marks

/-- A free action of the involutions with an invariant probability
and a continuous two-coloring. -/
structure FreeProbability (d : ℕ) where
  X : Type
  [topology : TopologicalSpace X]
  [meas : MeasurableSpace X]
  [borelX : BorelSpace X]
  [compact : CompactSpace X]
  [metro : TopologicalSpace.MetrizableSpace X]
  [second : SecondCountableTopology X]
  [point : Nonempty X]
  ρ : Fin d → X ≃ₜ X
  invol : ∀ i, Function.Involutive (ρ i)
  free : ∀ w : List (Fin d), w ≠ [] → w.IsChain (· ≠ ·) →
    ∀ x : X, Marks.walk (fun i => ρ i) w x ≠ x
  μ : Measure X
  [prob : IsProbabilityMeasure μ]
  inv : ∀ i, MeasurePreserving (ρ i) μ μ
  side : X → Bool
  continuous_side : Continuous side
  swap : ∀ i x, side (ρ i x) ≠ side x

namespace FreeProbability

attribute [instance] topology meas borelX compact metro second point prob

variable {d n : ℕ}

/-- A finite truncation of the tree of reduced words. -/
abbrev Ball (d n : ℕ) := {u : Position (Fin d) // u.val.length ≤ n}

local instance ballFinite : Finite (Ball d n) := by
  let : Finite {w : List (Fin d) // w.length ≤ n} := List.finite_length_le _ _
  apply Finite.of_injective (fun u : Ball d n =>
    (⟨u.val.val, u.property⟩ : {w : List (Fin d) // w.length ≤ n}))
  intro u v h
  exact Subtype.ext (Subtype.ext (congrArg (fun t : {w : List (Fin d) // w.length ≤ n} => t.val) h))

def origin (d n : ℕ) : Ball d n := ⟨Position.root, Nat.zero_le n⟩

/-- A generator fixes boundary points whose neighbor lies outside the ball. -/
def step (i : Fin d) (u : Ball d n) : Ball d n :=
  if h : (Position.push i u.val).val.length ≤ n then ⟨Position.push i u.val, h⟩ else u

theorem step_invol (i : Fin d) : Function.Involutive (step (n := n) i) := by
  intro u
  unfold step
  by_cases h : (Position.push i u.val).val.length ≤ n
  · simp only [h, dite_true]
    apply Subtype.ext
    simp [Position.invol i u.val, u.property]
  · simp [h]

theorem walk_origin (w : List (Fin d)) (hc : w.IsChain (· ≠ ·)) (hl : w.length ≤ n) :
    (walk step w (origin d n)).val.val = w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have he := ih hc.tail (by simp at hl; omega)
    let u := walk step w (origin d n)
    have hp : (Position.push i u.val).val = i :: w := by
      change Position.pushList i (walk step w (origin d n)).val.val = _
      rw [he]
      cases w with
      | nil => rfl
      | cons j w => simp [Position.pushList, (List.isChain_cons_cons.mp hc).1]
    change (step i u).val.val = _
    rw [step, dite_eq_left (show (Position.push i u.val).val.length ≤ n by rwa [hp])]
    exact hp

local instance permTopology (T : Type) : TopologicalSpace (Equiv.Perm T) := ⊥
local instance permDiscrete (T : Type) : DiscreteTopology (Equiv.Perm T) :=
  discreteTopology_bot _

private abbrev Space (d : ℕ) :=
  Equiv.Perm Bool × ((n : ℕ) → Equiv.Perm (Ball d n))

private def generator (i : Fin d) : Space d :=
  (Equiv.boolNot, fun _ => Function.Involutive.toPerm (step i) (step_invol i))

private theorem generator_square (i : Fin d) : generator i * generator i = 1 := by
  apply Prod.ext
  · ext b
    exact Bool.not_not b
  · funext n
    apply Equiv.ext
    exact step_invol i

private def move (i : Fin d) : Space d ≃ₜ Space d := Homeomorph.mulLeft (generator i)

private theorem move_invol (i : Fin d) : Function.Involutive (move i) := by
  intro x
  change generator i * (generator i * x) = x
  rw [← mul_assoc, generator_square, one_mul]

/-- At the radius of the word, evaluate the translated permutation on the
unique position sent to the root by the original permutation. -/
private theorem move_free (w : List (Fin d)) (hne : w ≠ []) (hc : w.IsChain (· ≠ ·))
    (x : Space d) : walk (fun i => move i) w x ≠ x := by
  let f (z : Space d) := z.2 w.length ((x.2 w.length).symm (origin d w.length))
  have hx : f x = origin d w.length := Equiv.apply_symm_apply _ _
  have h := map_walk (f := f) (σ := fun i => move i) (τ := step) (fun _ _ => rfl) w x
  intro he
  rw [he, hx] at h
  apply hne
  rw [← walk_origin w hc (le_refl _), ← h]
  rfl

/-- Haar measure normalized on the whole compact group is an invariant
probability. This construction works also for zero or one generator. -/
theorem exists_free (d : ℕ) : Nonempty (FreeProbability d) := by
  let : MeasurableSpace (Space d) := borel _
  let : BorelSpace (Space d) := ⟨rfl⟩
  let K : TopologicalSpace.PositiveCompacts (Space d) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ := Measure.haarMeasure K
  let : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := K)⟩
  refine ⟨{
    X := Space d
    ρ := move
    invol := move_invol
    free := move_free
    μ := μ
    inv := fun i => measurePreserving_mul_left μ (generator i)
    side := fun x => x.1 false
    continuous_side := ?_
    swap := ?_
  }⟩
  · exact (continuous_of_discreteTopology (f := fun z : Equiv.Perm Bool => z false)).comp
      continuous_fst
  · intro i x
    change (!(x.1 false)) ≠ x.1 false
    simp

end FreeProbability
end Paper2.Rooted
