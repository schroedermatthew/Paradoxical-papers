import Paper7.SparseBase

/-! # Paper 7 §13.3. Comparing finite neighborhoods

Words of length at most k record both the identifications in the ball
and membership in the residual domain.
-/

namespace Paper7.Sparse.Chart
variable {I W : Type} [TopologicalSpace W] (C : Chart I W)

def Same (U : Set W) (k : ℕ) (x z : W) :=
  (∀ u v : List I, u.length ≤ k → v.length ≤ k →
    (C.run u x = C.run v x ↔ C.run u z = C.run v z)) ∧
  ∀ u : List I, u.length ≤ k → (C.run u x ∈ U ↔ C.run u z ∈ U)

end Paper7.Sparse.Chart
