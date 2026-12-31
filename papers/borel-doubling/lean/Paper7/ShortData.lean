import Paper7.Boundary
import Paper7.TreeRadius

/-! # Paper 7, §§15.3–15.4. Counting three rounds before any exchanges

Each count is indexed at the departure vertex. The net current is
indexed at the head, as in the definition of divergence. Stationary
rounds are excluded from the counts. The unused capacity for arrivals
bounds how many paths can stay put in the final round.
-/

noncomputable section
open Paper7.Threshold Set Classical
namespace Paper7.TreeGame
variable {n : ℕ}

def shortNet (F M L : EdgeField n) : EdgeField n :=
  fun i y => (F i (turn i y) + M i (turn i y) + L i (turn i y)) -
    (F i y + M i y + L i y)

structure ShortData (f : X n → X n) (short : Prop) where
  F : EdgeField n
  M : EdgeField n
  L : EdgeField n
  mf : ∀ i, Measurable (F i)
  mm : ∀ i, Measurable (M i)
  ml : ∀ i, Measurable (L i)
  nonneg : ∀ i x, 0 ≤ F i x ∧ 0 ≤ M i x ∧ 0 ≤ L i x
  skip : short → ∀ i x, M i x = 0
  first : ∀ x, ∑ i ∈ (star x).activeSet, F i x ≤ 1
  last : ∀ x, ∑ i ∈ (star x).activeSet, L i (turn i x) ≤ 1
  middle : ∀ x, (∑ i ∈ (star x).activeSet, M i (turn i x)) ≤
    (∑ i ∈ (star x).activeSet, L i x) + (1 - ∑ i ∈ (star x).activeSet, L i (turn i x))
  divergence : ∀ x, div (shortNet F M L) x = if x ∈ range f then 0 else 1

end Paper7.TreeGame
