import Paper7.RegularParts
import Paper7.ForestHall

/-! # Paper 7, §13.3. Checking the ordinary matching on both actions

Here the perfect matchings need have no regularity. The Borel requirement
on a comeager set is separate and is the premise in Proposition4.
-/

open Paper7.Arrays.Example (Γ T)
open Paper7.TreeGame
namespace Paper7.Comeager

/-- Apply the finite neighbor tests on exactly the two invariant sets. -/
theorem ordinary_matchings {n : ℕ} (hn : 2 ≤ n) :
    (letI := action (rigidTrees n) rigidTrees_inv
     ∃ f : Bool × rigidTrees n ≃ rigidTrees n,
       ∀ p, (graph n (rigidTrees n)).Adj p.2 (f p)) ∧
    (letI := action (freeArrays n) freeArrays_inv
     ∃ f : Bool × freeArrays n ≃ freeArrays n,
       ∀ p, (graph n (freeArrays n)).Adj p.2 (f p)) := by
  constructor
  · let := action (rigidTrees n) rigidTrees_inv
    obtain ⟨finite,reg⟩ := tree_regular n
    exact forest_matching _ (tree_forest n) reg (by omega)
  · let := action (freeArrays n) freeArrays_inv
    obtain ⟨acyc,finite,reg⟩ := array_forest n
    exact forest_matching _ acyc reg (by omega)

end Paper7.Comeager
