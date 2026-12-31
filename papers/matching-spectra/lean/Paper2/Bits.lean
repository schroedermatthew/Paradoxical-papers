import Mathlib.Tactic.Linarith
import Paper2.Games

noncomputable section
open Classical
namespace Paper2.EdgeGame

def EventuallyPeriodic (b : ℕ → Bool) :=
  ∃ n p : ℕ, 0 < p ∧ ∀ k ≥ n, b (k+p) = b k

def squares (n : ℕ) : Bool := decide (∃ m : ℕ, n = m^2)

theorem aperiodic : ¬ EventuallyPeriodic squares := by
  rintro ⟨n,p,hp,hper⟩
  let m := n+p
  have hm : n ≤ m^2 := by unfold m; nlinarith
  have he := hper _ hm
  have ht : squares (m^2) = true := decide_eq_true ⟨m,rfl⟩
  rw [ht] at he
  obtain ⟨j,hj⟩ := of_decide_eq_true he
  rcases le_or_gt j m with h | h
  · nlinarith
  · have ht : (m+1)^2 ≤ j^2 := Nat.pow_le_pow_left h _
    unfold m at *
    nlinarith

theorem read_periodic {P : Type*} {f : P → P} {x : P} (bit : P → Bool)
    (h : ∃ n p : ℕ, 0 < p ∧ ∀ k ≥ n, f^[k+p] x = f^[k] x) :
    EventuallyPeriodic (fun i => bit (f^[i] x)) := by
  obtain ⟨n,p,hp,he⟩ := h
  exact ⟨n,p,hp,fun k hk => congrArg bit (he k hk)⟩

variable {K M : Type*} {s : Score K M} {k : ℕ}

/-- A player can prescribe the common bit at depth r. If the exceptional
score points into that half, the bits must be eventually periodic. -/
structure BitControl (s : Score K M) (k : ℕ) : Prop where
  left : ∀ e b, ∃ σ : First M, ∀ v, s e (againstSecond σ v) v < 0 → EventuallyPeriodic b
  right : ∀ e b, ∃ τ : Second M, ∀ u, k < s e u (againstFirst τ u) → EventuallyPeriodic b

theorem BitControl.conditions (h : BitControl s k)
    (hd : ∀ e (m : ℕ), m < k → Lower s e (m+1) ∨ Upper s e m) :
    Conditions s k := by
  refine ⟨?_,?_,hd⟩
  · intro e
    obtain ⟨σ,hσ⟩ := h.left e squares
    exact ⟨σ,fun v => le_of_not_gt (fun h => aperiodic (hσ v h))⟩
  · intro e
    obtain ⟨τ,hτ⟩ := h.right e squares
    exact ⟨τ,fun u => le_of_not_gt (fun h => aperiodic (hτ u h))⟩

end Paper2.EdgeGame
