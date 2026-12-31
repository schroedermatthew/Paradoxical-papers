import Paper2.FullSupport

/-! The invariant probability argument of Section 10.4, for a minimal regular
graph with a clopen route from its left side to a proper clopen part of its right side. -/

namespace Paper2.Graph

open Avoidance

variable {V I : Type*} [TopologicalSpace V] [CompactSpace V] [Fintype I] {G : Graph V I}

/-- The probability contradiction in Section 10.4. The identity identifies
the left side with Y. The remaining clopen Z is nonempty, and minimality forces
it to have positive mass. -/
theorem Minimal.no_prob_of_extra_sheet (hmin : G.Minimal) {d : ℕ} (hd : G.Regular d)
    (hd' : 0 < d) {Y Z : Set V} (hY : IsClopen Y) (hZ : IsClopen Z) (hne : Z.Nonempty)
    (hdis : Disjoint Y Z) (hcover : G.leftᶜ = Y ∪ Z)
    (hI : G.Route (stack G.left 1) (stack Y 1)) : ¬HasInvariantProb G.pairs := by
  rintro ⟨ν, hv, hs⟩
  have hν := prob_value hv
  have hi := hI.preserves hν hs
  rw [hν.stack G.left_clopen, hν.stack hY, one_smul, one_smul] at hi
  have he := hd.equal_mass hd' hv hs
  rw [hcover,hν.union _ _ hY hZ hdis,hi] at he
  linarith [hmin.full_support hv hs hZ hne]

end Paper2.Graph
