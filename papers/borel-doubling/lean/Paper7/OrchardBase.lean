import Paper7.BandSample

/-! # Paper 7 §13.2. A covered binary interior with prescribed outlets

The word records the newest letter first. At every zero label the
reserved edge of color zero leads to a point satisfying the property
requested for that word. No measurability of this property is required.
-/

open Paper7.Threshold Paper7.Barrier

namespace Paper7.TreeGame

structure Orchard (n : ℕ) (p : EdgeField n) (R : List Bool → Palette n → X n → Prop) where
  Y : Type
  pt : Y → X n
  word : Y → List Bool
  root : Y
  empty : word root = []
  child : Y → Bool → Palette n
  next : Y → Bool → Y
  input : ∀ x b, child x b ∈ (star (pt x)).inc
  step : ∀ x b, turn (child x b) (pt x) = pt (next x b)
  append : ∀ x b, word (next x b) = b :: word x
  covered : ∀ x, div p (pt x) = 0
  closed : ∀ x i, 0 < heightLabel (word x) → ∃ y, pt y = turn i (pt x) ∧
    heightLabel (word x) ≤ heightLabel (word y) + 1
  port : ∀ x, heightLabel (word x) = 0 → R (word x) 0 (turn 0 (pt x))

end Paper7.TreeGame
