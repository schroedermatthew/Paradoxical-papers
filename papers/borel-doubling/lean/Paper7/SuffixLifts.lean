import Paper7.MeetingPhysical

/-! # Paper 7, §15.3. Suffix traversal counts under a change of prefix

Words act by folding from the right. A position j in a suffix has
already traversed the letters strictly to its right. Count the ordered
traversals at each physical edge with their positions, including repeats.
-/

open Function Set Paper7.Threshold Paper2.Rooted Paper2.Marks
namespace Paper7.TreeGame.Fine.Geodesic.Lift

variable {n : ℕ} {V : Type} (L : Lift n V)

/-- Occurrences of the specified directed edge contributed by one suffix. -/
def visits (x : X n) (w s : List (Palette n)) (v u : V) : Set (V × Fin s.length) :=
  {q | L.atRoot q.1 = x ∧ walk L.next (s.drop (q.2.val+1)) (walk L.next w q.1) = v ∧
    L.next (s.get q.2) v = u}

/-- Reindex by the lift reached at the cut. This gives an actual bijection
of occurrences even if the fiber of a rooted type is infinite. -/
theorem visits_bijective (x : X n) (w s : List (Palette n)) (v u : V) :
    BijOn (Prod.map (walk L.next w) id) (L.visits x w s v u)
      (L.visits (walk turn w x) [] s v u) := by
  have h := L.bijective_word x w
  refine ⟨fun q hq => ⟨h.mapsTo hq.1,hq.2⟩,?_,?_⟩
  · intro a ha b hb e
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    exact Prod.ext (h.injOn ha.1 hb.1 e₁) e₂
  · rintro ⟨a,j⟩ ⟨ha,hj⟩
    obtain ⟨b,hb,rfl⟩ := h.surjOn ha
    exact ⟨(b,j),⟨hb,hj⟩,rfl⟩

theorem suffix_counts {x y : X n} {w r : List (Palette n)}
    (same : walk turn w x = walk turn r y) (s : List (Palette n)) (v u : V) :
    Nonempty (↥(L.visits x w s v u) ≃ ↥(L.visits y r s v u)) := by
  have a := (L.visits_bijective x w s v u).equiv
  rw [same] at a
  exact ⟨a.trans (L.visits_bijective y r s v u).equiv.symm⟩

end Paper7.TreeGame.Fine.Geodesic.Lift
