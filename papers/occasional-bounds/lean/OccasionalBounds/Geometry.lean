import OccasionalBounds.Windows

/-! # §2. Closed integer balls of a proper extended metric along E -/

noncomputable section
open Set Filter
namespace OccasionalBounds
variable {X : Type} [MeasurableSpace X] {E : Setoid X}

structure Geometry (E : Setoid X) extends Windows E where
  self : ∀ n x, x ∈ W n x
  zero : ∀ x y, y ∈ W 0 x → x = y
  symm : ∀ {n x y}, y ∈ W n x → x ∈ W n y
  mono : ∀ {n m x y}, n ≤ m → y ∈ W n x → y ∈ W m x
  triangle : ∀ {n m x y z}, y ∈ W n x → z ∈ W m y → z ∈ W (n+m) x

/-- The first tested radius is one. -/
def Geometry.positive (B : Geometry E) : Windows E where
  W n := B.W (n+1)
  finite _ _ := B.finite _ _
  borel _ := B.borel _
  sub _ _ _ := B.sub _ _ _
  large x y e := (B.large x y e).mono (fun i h => B.mono (Nat.le_succ i) h)

end OccasionalBounds
