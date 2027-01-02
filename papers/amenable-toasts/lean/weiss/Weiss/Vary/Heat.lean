import Weiss.Vary.Cost
import FOne.Heat

/-! # Reduction of the Fourier estimates to a packed chart -/

set_option autoImplicit false
noncomputable section
open scoped Classical Pointwise
open Finset Real
open FOne (ind Tests Vec Scale moment)

namespace Weiss.Vary

variable {m L n : ℕ} {P : ℝ}

def packed (A : Chart m L) : Tests m := fun i => A (A.place i)

theorem moment_pack (A : Chart m L) (u : Vec L) (b : Bool) (k : ℕ) :
    moment A.val u b k = moment (packed A) (u ∘ A.place) b k :=
  A.pack (fun i => ind (A i b) * cos ((k : ℝ) * u i)) (by
    intro i hi
    simp [ind, hi])

theorem heat_pack (A : Chart m L) (u : Vec L) :
    heat n A u = FOne.heat n (packed A) (u ∘ A.place) := by
  simp only [heat, FOne.heat, moment_pack]

theorem heat_le (n : ℕ) (A : Chart m L) (u : Vec L) :
    heat n A u ≤ 2 * (n : ℝ) * m := by
  rw [heat_pack]
  exact FOne.heat_le ..

theorem heat_fold (n : ℕ) (A : Chart m L) (u : Vec L) :
    heat n A (fun i => arccos (cos (u i))) = heat n A u := by
  rw [heat_pack, heat_pack]
  exact FOne.heat_fold n (packed A) (u ∘ A.place)

/-- The trace uses one variation for every name. All terms outside the chart
vanish identically, so the fixed-size estimate applies without any loss. -/
theorem heat_trace (h : Scale n m P) (A : Chart m L) (u : Vec L)
    (hu : ∀ i, |u i| ≤ 4) :
    (∑ i, curve n A u i) - (1/P^4) * (∑ i, slope n A u i * u i) ≤
      -heat n A u + (m : ℝ) / P ^ 6 := by
  rw [A.pack (fun i => curve n A u i) (by
        intro i hi
        simp [curve, ind, hi]),
      A.pack (fun i => slope n A u i * u i) (by
        intro i hi
        simp [slope, ind, hi]), heat_pack]
  simpa only [curve, slope, FOne.curve, FOne.slope, moment_pack, packed, Function.comp_apply] using
    FOne.heat_trace h (packed A) (u ∘ A.place) (fun i => hu (A.place i))

end Weiss.Vary
