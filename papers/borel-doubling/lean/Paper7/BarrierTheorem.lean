import Paper7.BarrierInterior
import Paper7.BarrierRegular

/-! # Paper 7 §12. Theorem 2 and its binary consequence from a stationary interior -/

noncomputable section
open Paper7.Barrier Paper7.Threshold Paper2.EdgeGame Set Function Classical
open Paper7.Arrays.Example (Γ)
open MeasureTheory
namespace Paper7.TreeGame

variable {n : ℕ} [NeZero n]

/-- The remaining construction is independent of the injection, its
omissions, and the distance bounds. It supplies a stationary sample with
the specified exterior strategies and a continuous parent reader. -/
def StationaryInteriors (n : ℕ) [NeZero n] : Prop :=
  ∀ τ : Palette n → Second ℕ, ∃ parent : X n → X n,
    Continuous parent ∧ (∀ x, ∃ c, turn c x = parent x) ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω),
      IsProbabilityMeasure μ ∧ Nonempty (Samples n τ parent Ω μ)

/-- §12.1 gives the strategies for the omitted set directly. The geometric
law is then used only once, before selecting any requested walk. -/
theorem interior_from_compression (hn : 2 ≤ n) (build : StationaryInteriors n)
    (f : X n → X n) (hf : Measurable f) (hi : Injective f)
    (S : Finset (Γ n)) (move : ∀ x, ∃ g ∈ S, g • x = f x)
    (h : Barrier.Complete turn (range f)ᶜ) :
    ∃ (K : ℕ) (parent : X n → X n), Continuous parent ∧
      (∀ x, ∃ c, turn c x = parent x) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω),
        IsProbabilityMeasure μ ∧ ∃ (L : InteriorLaw (Palette n) μ)
          (T : Interior L turn h.dist K), T.Reads parent := by
  obtain ⟨p,K,hp,hb,he,hK⟩ :=
    section_game_bound hn f hf hi S move (omitted_measurable S move hf) h
  have avail (i : Palette n) : ∃ t : Second ℕ, ∀ a,
      Goal (score p) (nearDist h.dist) true i K (a,againstFirst t a) := hK true i
  choose τ gate using avail
  obtain ⟨parent,hc,hs,Ω,M,μ,hμ,⟨A⟩⟩ := build τ
  refine ⟨K,parent,hc,hs,Ω,M,μ,hμ,?_⟩
  apply A.build p gate _ _ (A.integrable p hp hb)
  · intro x
    rw [he]
    split <;> omega
  · intro x hx
    rw [he] at hx
    have hcov : x ∈ range f := by_contra fun hh => by simp [hh] at hx
    exact Nat.pos_of_ne_zero fun hz => (h.zero x).mp hz hcov

/-- Theorem 2 on the rooted space and the finite binary record of §12.5.
The explicit injection gives the claimed lower bound of 2^m distinct points. -/
theorem distance_and_records (hn : 2 ≤ n) (build : StationaryInteriors n)
    (f : X n → X n) (hf : Measurable f) (hi : Injective f)
    (S : Finset (Γ n)) (move : ∀ x, ∃ g ∈ S, g • x = f x)
    (h : Barrier.Complete turn (range f)ᶜ) :
    ∃ (B : ℕ) (parent : X n → X n), Tracks turn h.dist B ∧ Continuous parent ∧
      (∀ x, ∃ c, turn c x = parent x) ∧
      ∃ x : X n, ∀ m : ℕ, ∃ y : (Fin m → Bool) → X n, Injective y ∧
        (∀ b, ∃ w : List (Palette n), w.length = 2*(B+1)*m ∧ w.foldr turn x = y b) ∧
        ∀ b (i : Fin m), B < h.dist (parent^[B+1 + 2*(B+1)*(m-1-i.val)] (y b)) ↔ b i = true := by
  obtain ⟨K,P,hP,hs,Ω,M,μ,hμ,L,T,read⟩ := interior_from_compression hn build f hf hi S move h
  exact ⟨K+2,P,T.distance_walks h.distance,hP,hs,T.records h.distance P read⟩

end Paper7.TreeGame
