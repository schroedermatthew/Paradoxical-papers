import FiniteDeadlines.Tails

/-! # §4.3. Exhausting symmetric finite balls and closeness -/

namespace FiniteDeadlines

structure Balls (G : Type*) [Group G] where
  K : ℕ → Finset G
  mono : Monotone K
  one : ∀ n, (1 : G) ∈ K n
  inv : ∀ {n g}, g ∈ K n → g⁻¹ ∈ K n
  mul : ∀ {m n g h}, g ∈ K m → h ∈ K n → g * h ∈ K (m+n)
  full : ∀ g, ∃ n, g ∈ K n

variable {G X : Type*} [Group G] [MulAction G X]

def Balls.close (B : Balls G) (n : ℕ) (x y : X) := ∃ g ∈ B.K n, g • x = y

end FiniteDeadlines
