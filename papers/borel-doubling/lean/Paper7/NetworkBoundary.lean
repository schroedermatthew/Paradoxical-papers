import Paper7.NetworkSelector

/-! # Paper 7, §14.1. The boundary and propagation conclusions together -/

open Paper7.Threshold Paper7.Barrier Paper2.EdgeGame Set Function Classical
open Paper7.Arrays.Example (Γ)
namespace Paper7.TreeGame
variable {n : ℕ} [NeZero n]

/-- The one Borel selector is defined even at a point where an input
fails. A positive incoming flow propagates whenever all inputs are good. -/
theorem boundary_and_propagation (hn : 2 ≤ n) (f : X n → X n) (hf : Measurable f)
    (hi : Injective f) (S : Finset (Γ n)) (move : ∀ x, ∃ a ∈ S, a • x = f x)
    (h : Barrier.Complete turn (range f)ᶜ) :
    ∃ (p : EdgeField n) (g t : X n → Palette n),
      (∀ i, Measurable (p i)) ∧ (∃ B : ℤ, 0 ≤ B ∧ ∀ i x, -B ≤ p i x ∧ p i x ≤ B) ∧
      (∀ x, div p x = if x ∈ range f then 0 else 1) ∧
      (∀ i, MeasurableSet {x | g x = i}) ∧ (∀ i, MeasurableSet {x | t x = i}) ∧
      (∀ x, g x ∈ (star x).out → h.dist (turn (g x) x) < h.dist x) ∧
      (∀ x, t x ∈ (star x).out) ∧
      (∀ c, ∃ σ : First ℕ, ∀ b, GoodEdge p g c (head c (againstSecond σ b) b)) ∧
      ∀ x, (∀ i ∈ (star x).inc, GoodEdge p g i x) →
        GoodEdge p g (t x) (turn (t x) x) ∧
        ((∃ i ∈ (star x).inc, 0 < p i x) → 0 < p (t x) (turn (t x) x)) := by
  obtain ⟨p,g,hp,hb,hd,hg,off,lt,force⟩ := compression_boundary hn f hf hi S move h
  obtain ⟨t,mt,out,pos,back⟩ := propagatingChoice p g hp hg
  have valid (x) (hx : g x ∈ (star x).out) :=
    (lt x (by_contra fun e => (star x).unique (off _ e) hx)).1
  refine ⟨p,g,t,hp,hb,hd,hg,mt,valid,out,force,propagate p g h.dist
    (fun x => by rw [hd];split <;> omega) ?_ valid t out pos back⟩
  intro x eq
  rw [hd] at eq
  split at eq
  · exact (lt _ (by assumption)).1
  · omega

end Paper7.TreeGame
