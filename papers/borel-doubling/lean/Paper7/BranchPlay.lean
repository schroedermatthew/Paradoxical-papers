import Paper7.BranchPlayTree

/-! # Paper 7, §13.2. The prescribed finite piece at the reserved color

The arriving edge has color zero and enters the new vertex. A terminal
distance is required only when the original reserved flow vanishes.
-/

noncomputable section
open Paper7.Barrier Paper7.Threshold Set
namespace Paper7.TreeGame.Garden

/-- Solve the finite piece for every opposing play on the reserved edge. -/
theorem piece {n : ℕ} [NeZero n] (P : Coloring n) (p : EdgeField n)
    (hd : ∀ x, 0 ≤ div p x) (d : X n → ℕ) (hg : GraphDistance turn d) (K : ℕ)
    (gate : ∀ i r, ∃ f : Stream → Stream, Causal f ∧ ∀ a, let x := atEnd i r a (f a)
      value p i r x ≤ 0 ∧ (value p i r x = 0 → d (turn i x) ≤ K))
    (U : Set (List (Fin (2*n)))) (pref : Leaves U) (D : ℕ)
    (bound : ∀ u ∈ U, u.length ≤ D) :
    ∃ f : Stream → Stream, Causal f ∧ ∀ a, let z := head 0 a (f a)
      p 0 z ≤ 0 ∧ (p 0 z = 0 → ∀ u ∈ U, P.Legal z 0 0 u ∧ d (P.walk z 0 u) ≤ K+1) := by
  have h : (0 : Palette n) ∉ range (P.paint 0) := by
    rintro ⟨j,hj⟩
    exact P.zero 0 j hj
  obtain ⟨f,hf,sol⟩ := Branch.tree P p hd d hg K gate D 0 0 true h U pref bound
  refine ⟨f,hf,fun a => ?_⟩
  simpa only [atEnd,ite_true,value,neg_nonneg,neg_eq_zero,Branch.Demand] using sol a

/-- Reorient the two distance-game strategies from §12.1 at the current star. -/
theorem Branch.facing_of_inside {n : ℕ} [NeZero n] {p : EdgeField n}
    {d : X n → ℕ} {K : ℕ}
    (h : ∀ r c, Inside r (Goal (score p) (nearDist d) r c K)) (i : Palette n) (r : Bool) :
    ∃ f : Stream → Stream, Causal f ∧ ∀ a, let x := atEnd i r a (f a)
      value p i r x ≤ 0 ∧ (value p i r x = 0 → d (turn i x) ≤ K) := by
  cases r
  · obtain ⟨τ,hτ⟩ := h true i
    refine ⟨Paper2.EdgeGame.againstFirst τ,causal_second τ,fun a => ?_⟩
    have ha := hτ a
    simp [Goal,inward,nearDist,score,atEnd,value,invol i _] at ha ⊢
    omega
  · obtain ⟨σ,hσ⟩ := h false i
    refine ⟨Paper2.EdgeGame.againstSecond σ,causal_first σ,fun a => ?_⟩
    have ha := hσ a
    simp [Goal,inward,nearDist,score,atEnd,value] at ha ⊢
    omega

/-- The finite response directly from the common bound for the two distance games. -/
theorem piece_of_inside {n : ℕ} [NeZero n] (P : Coloring n) (p : EdgeField n)
    (hd : ∀ x, 0 ≤ div p x) (d : X n → ℕ) (hg : GraphDistance turn d) (K : ℕ)
    (h : ∀ r c, Inside r (Goal (score p) (nearDist d) r c K))
    (U : Set (List (Fin (2*n)))) (pref : Leaves U) (D : ℕ)
    (bound : ∀ u ∈ U, u.length ≤ D) :
    ∃ f : Stream → Stream, Causal f ∧ ∀ a, let z := head 0 a (f a)
      p 0 z ≤ 0 ∧ (p 0 z = 0 → ∀ u ∈ U, P.Legal z 0 0 u ∧ d (P.walk z 0 u) ≤ K+1) :=
  piece P p hd d hg K (Branch.facing_of_inside h) U pref D bound

end Paper7.TreeGame.Garden
