import Paper7.GardenBranch

/-! # Paper 7, §13.2. Counting terminals from one fixed interior root -/

noncomputable section
open Paper7.Growth Paper7.Threshold Paper7.Barrier
open Set Classical Function Filter
namespace Paper7.TreeGame.Garden.Plan

variable {n K : ℕ} [NeZero n] {p : EdgeField n}

/-- The same interior realizes every required block. A point of the
section is counted at most once per word of length at most K+1. -/
theorem result (L : Plan n K) (P : Coloring n) {A : Set (X n)}
    (h : Barrier.Complete turn A) (T : Orchard n p (L.request P h.dist))
    {w : ℕ → ℝ} (en : L.Enough w) : Estimate n w (counts A (T.pt T.root)) := by
  let x := T.pt T.root
  let B := (Fintype.card (Palette n)+1)^(K+1)
  have M : 0 < B := by unfold B; positivity
  have up (r : ℕ) : counts A x r ≤ 4 * (2*n:ℝ)^r := by
    unfold counts
    exact_mod_cast (Finset.card_filter_le (orbit x r) (· ∈ A)).trans (orbit_card x r)
  apply en (counts A x) 4 B (by exact_mod_cast M)
    (by intro r; unfold counts; positivity) (Eventually.of_forall up)
  intro j hj r hr fit
  obtain ⟨z,hz⟩ := L.at_radius P h.dist T j hj r hr fit
  let t := fun v : Fin (depth K j r - L.d j r) → Fin (2*n) =>
    P.walk z 0 (expand (L.d j r) (L.words j r) v)
  have inj : Injective t := by
    intro i k eq
    apply expand_inj (L.d j r) (L.words j r) (depth K j r - L.d j r)
    exact P.distinct z (hz i).1 (hz k).1 (by rw [expand_size,expand_size]) eq
  have rk := (L.lower j).trans (Finset.mem_Ico.mp hr).1
  have recd := receipts turn invol h x r (r-(K+1)) (K+1) (2*n)
    (depth K j r - L.d j r) (by omega) t inj (fun i => (hz i).2.2) (fun i => (hz i).2.1)
  unfold B counts orbit
  exact_mod_cast recd

end Paper7.TreeGame.Garden.Plan
