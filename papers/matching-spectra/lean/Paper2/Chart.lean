import Paper2.Marks

namespace Paper2

/-- A Borel family of oriented cycles with disjoint position sets. -/
structure Chart {P I : Type*} [MeasurableSpace P] (τ : I → P → P) where
  n : ℕ
  D : Set P
  borel : MeasurableSet D
  e : Fin n → P ≃ᵐ P
  disjoint : Pairwise fun i j => Disjoint (e i '' D) (e j '' D)
  next : Equiv.Perm (Fin n)
  c : Fin n → I
  distinct : ∀ i, c (next i) ≠ c i
  step : ∀ i x, x ∈ D → τ (c i) (e i x) = e (next i) x
  connected : ∀ i j x, x ∈ D → ∃ w, Marks.walk τ w (e i x) = e j x

end Paper2
