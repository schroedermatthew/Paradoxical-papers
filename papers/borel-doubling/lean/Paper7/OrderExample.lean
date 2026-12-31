import Paper7.OrderWords
import Paper7.OrderPhysical
import Paper7.Examples

/-!
# Paper 7, §§8.4 and 9. Concrete checks on the finite divisions

Apply both numerical bounds and compatibility to the array spaces themselves.
The hypotheses include their nonemptiness and their actual alphabet of
involutions. Test the cyclic order at the minimum size and at both parities.
-/

namespace Paper7.Ordering

example : (List.finRange 2).map (fun i => (zigzag i).val) = [0,1] := by decide

example : (List.finRange 6).map (fun i => (zigzag i).val) = [0,2,4,5,3,1] := by decide

example : (List.finRange 7).map (fun i => (zigzag i).val) = [0,2,4,6,5,3,1] := by decide

open Paper7.Arrays.Example

local instance (n : ℕ) : MeasurableSpace (T n) := borel (T n)
local instance (n : ℕ) : BorelSpace (T n) := ⟨rfl⟩

/-- A nonempty family of compact actions to which the ordered divisions apply.
Every n ≥ 1 works, and the period is exact for every requested length k+2. -/
theorem array_divisions (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (T n) ∧ PositionDivisions (step n) (T n) ∧ ∀ k,
      (∃ L : Lists.Block (Steps (Generator (step n) (X := T n)) 6) k,
        ByWords (step n) 6 L.next) ∧
      (∃ σ : T n ≃ᵐ T n, ByWords (step n) 10 σ ∧
        ∀ x, Function.minimalPeriod (⇑σ) x = k+2) := by
  let _ := countable n
  let _ : TopologicalSpace.MetrizableSpace (T n) := inferInstance
  let _ : Nonempty (T n) := nonempty n hn
  have hs (i : Alphabet n) : ∃ j, step n j = (step n i)⁻¹ :=
    ⟨i,(inv_eq_of_mul_eq_one_left (step_mul_self n i)).symm⟩
  exact ⟨inferInstance,theoremB_c_words hs (step_generates n) (array_no_probability n)⟩

end Paper7.Ordering
