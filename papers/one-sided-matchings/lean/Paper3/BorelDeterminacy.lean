import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Paper 3, Appendix A.3: Martin's Borel determinacy and abstract edge-game primitives

Defines the opponent-prefix formulation `GaleStewart.BorelDeterminacy` of Martin's theorem
[Mar75] (proved in `Paper3.Martin`), transfers it to games over any nonempty countable discrete
move alphabet (`GaleStewart.borelDeterminacy_of_countable`), and supplies the abstract
simultaneous-play recursion (`EdgeGame.simultaneous`), game-value extraction (`EdgeGame.values`),
and star-center strategy joining (`EdgeGame.join_first`, `EdgeGame.join_second`) used in
Appendix A.3 (`EdgeGames.lean`).
-/

noncomputable section
open Classical

namespace Paper3

/-! ### Martin's Borel determinacy theorem [Mar75] -/

namespace GaleStewart

/-- Interleave Player 0's moves `a : ℕ → α` and Player 1's moves `b : ℕ → α` into one play. -/
def interleave {α : Type*} (a b : ℕ → α) : ℕ → α :=
  fun n => if n % 2 = 0 then a (n / 2) else b (n / 2)

/-- Extract the prefix of length `r` of a play `u : ℕ → α`. -/
def before {α : Type*} (u : ℕ → α) (r : ℕ) (j : Fin r) : α := u j.val

/-- Player 0 strategy: chooses move `r` from Player 1's first `r` moves. -/
abbrev First (α : Type*) := (r : ℕ) → (Fin r → α) → α

/-- Player 1 strategy: chooses move `r` from Player 0's first `r + 1` moves. -/
abbrev Second (α : Type*) := (r : ℕ) → (Fin (r + 1) → α) → α

/-- Player 0's play when following strategy `σ` against `b`. -/
def againstSecond {α : Type*} (σ : First α) (b : ℕ → α) : ℕ → α :=
  fun r => σ r (before b r)

/-- Player 1's play when following strategy `τ` against `a`. -/
def againstFirst {α : Type*} (τ : Second α) (a : ℕ → α) : ℕ → α :=
  fun r => τ r (before a (r + 1))

/-- **Martin's Borel Determinacy Theorem [Mar75]**: every Borel Gale–Stewart game on `ℕ`
is determined (using the standard Baire-space Borel σ-algebra on `ℕ → ℕ`). -/
def BorelDeterminacy : Prop :=
  ∀ (A : Set (ℕ → ℕ)), @MeasurableSet (ℕ → ℕ) (borel (ℕ → ℕ)) A →
    (∃ σ : First ℕ, ∀ b : ℕ → ℕ, interleave (againstSecond σ b) b ∈ A) ∨
    (∃ τ : Second ℕ, ∀ a : ℕ → ℕ, interleave a (againstFirst τ a) ∉ A)

/-- Transfer `BorelDeterminacy` to a game on `(ℕ → M) × (ℕ → M)` where `M` is a nonempty
countable discrete type (`Encodable M` via `Countable M`). -/
theorem borelDeterminacy_of_countable (hBD : BorelDeterminacy)
    {M : Type*} [Countable M] [Nonempty M] [TopologicalSpace M] [DiscreteTopology M]
    (A : Set ((ℕ → M) × (ℕ → M)))
    (hA : @MeasurableSet ((ℕ → M) × (ℕ → M)) (borel _) A) :
    (∃ σ : First M, ∀ b : ℕ → M, (againstSecond σ b, b) ∈ A) ∨
    (∃ τ : Second M, ∀ a : ℕ → M, (a, againstFirst τ a) ∉ A) := by
  let : Encodable M := Encodable.ofCountable M
  let d0 : M := Classical.arbitrary M
  let dec (n : ℕ) : M := (Encodable.decode (α := M) n).getD d0
  let enc (m : M) : ℕ := Encodable.encode m
  have hdec_enc : ∀ m : M, dec (enc m) = m := fun m => by simp [dec, enc]
  let φ : (ℕ → ℕ) → (ℕ → M) × (ℕ → M) := fun p =>
    (fun r => dec (p (2 * r)), fun r => dec (p (2 * r + 1)))
  have hφ_cont : Continuous φ :=
    (continuous_pi fun r => (continuous_of_discreteTopology (f := dec)).comp (continuous_apply (2 * r))).prodMk
      (continuous_pi fun r => (continuous_of_discreteTopology (f := dec)).comp (continuous_apply (2 * r + 1)))
  have hφ_meas : @Measurable (ℕ → ℕ) ((ℕ → M) × (ℕ → M)) (borel _) (borel _) φ := by
    let : MeasurableSpace (ℕ → ℕ) := borel (ℕ → ℕ)
    let : MeasurableSpace ((ℕ → M) × (ℕ → M)) := borel ((ℕ → M) × (ℕ → M))
    have : BorelSpace (ℕ → ℕ) := ⟨rfl⟩
    have : BorelSpace ((ℕ → M) × (ℕ → M)) := ⟨rfl⟩
    exact hφ_cont.measurable
  have hpre : @MeasurableSet (ℕ → ℕ) (borel (ℕ → ℕ)) (φ ⁻¹' A) := hφ_meas hA
  rcases hBD (φ ⁻¹' A) hpre with ⟨σ, hσ⟩ | ⟨τ, hτ⟩
  · left
    refine ⟨fun r pref => dec (σ r (fun j => enc (pref j))), fun b => ?_⟩
    have hb := hσ (fun r => enc (b r))
    have hEq : φ (interleave (againstSecond σ (fun r => enc (b r))) (fun r => enc (b r))) =
        (againstSecond (fun r pref => dec (σ r (fun j => enc (pref j)))) b, b) := by
      ext r
      · simp only [φ, interleave, Nat.mul_mod_right, ↓reduceIte, againstSecond]
        have hdiv : 2 * r / 2 = r := by omega
        generalize 2 * r / 2 = m at hdiv ⊢
        subst hdiv; rfl
      · have h2 : (2 * r + 1) / 2 = r := by omega
        simp [φ, interleave, h2, hdec_enc]
    rw [← hEq]
    exact hb
  · right
    refine ⟨fun r pref => dec (τ r (fun j => enc (pref j))), fun a => ?_⟩
    have ha := hτ (fun r => enc (a r))
    have hEq : φ (interleave (fun r => enc (a r)) (againstFirst τ (fun r => enc (a r)))) =
        (a, againstFirst (fun r pref => dec (τ r (fun j => enc (pref j)))) a) := by
      ext r
      · have hdiv : 2 * r / 2 = r := by omega
        simp [φ, interleave, hdiv, hdec_enc]
      · simp only [φ, interleave, show (2 * r + 1) % 2 ≠ 0 by omega, ↓reduceIte, againstFirst]
        have h2 : (2 * r + 1) / 2 = r := by omega
        generalize (2 * r + 1) / 2 = m at h2 ⊢
        subst h2; rfl
    rw [← hEq]
    exact ha

end GaleStewart

/-! ### Abstract integer edge games and strategy joining (Appendix A.3) -/

namespace EdgeGame

open GaleStewart

variable {K M J : Type*}

/-- Simultaneous play recursion: a family of exterior replies whose round `r` depends only on
completed rounds `< r` produces a unique joint sequence of moves. -/
theorem simultaneous (F : (r : ℕ) → (Fin r → J → M) → J → M) :
    ∃ u : ℕ → J → M, ∀ r, u r = F r (before u r) := by
  let step := fun r (prev : ∀ j : ℕ, j < r → J → M) => F r (fun i => prev i.1 i.2)
  exact ⟨Nat.lt_wfRel.wf.fix step, fun r => WellFounded.fix_eq _ _ _⟩

/-- Score function for edge games indexed by kinds `K` and move alphabet `M`. -/
abbrev Score (K M : Type*) := K → (ℕ → M) → (ℕ → M) → ℤ

variable (p : Score K M) (k : ℕ)

/-- Player 0 can force score at least `z` in the edge game for kind `e`. -/
def Lower (e : K) (z : ℤ) : Prop := ∃ σ : First M, ∀ b, z ≤ p e (againstSecond σ b) b

/-- Player 1 can force score at most `z` in the edge game for kind `e`. -/
def Upper (e : K) (z : ℤ) : Prop := ∃ τ : Second M, ∀ a, p e a (againstFirst τ a) ≤ z

/-- Determinacy and `[0, k]`-boundedness conditions for a score function. -/
structure Conditions : Prop where
  nonneg : ∀ e, Lower p e 0
  bounded : ∀ e, Upper p e k
  determined : ∀ e (m : ℕ), m < k → Lower p e (m + 1) ∨ Upper p e m

/-- Extract the game value `v e ∈ {0, ..., k}` for every edge kind `e` (Appendix A.3):
the largest integer in `{0, ..., k}` forced by Player 0, which is simultaneously an upper
bound forced by Player 1. -/
theorem values (h : Conditions p k) :
    ∃ v : K → ℕ, ∀ e, v e ≤ k ∧ Lower p e (v e) ∧ Upper p e (v e) := by
  suffices ∀ e, ∃ n : ℕ, n ≤ k ∧ Lower p e n ∧ Upper p e n from Classical.axiomOfChoice this
  intro e
  let s : Finset ℕ := (Finset.range (k + 1)).filter fun n : ℕ => Lower p e (n : ℤ)
  have hs : s.Nonempty := ⟨0, by simp [s, h.nonneg]⟩
  let n : ℕ := s.max' hs
  obtain ⟨hn, hl⟩ := Finset.mem_filter.mp (s.max'_mem hs)
  have hm : n ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  refine ⟨n, hm, hl, ?_⟩
  rcases hm.eq_or_lt with he | ht
  · rw [he]; exact h.bounded e
  · rcases h.determined e n ht with hl' | hu
    · have hle : n + 1 ≤ n := Finset.le_max' s (n + 1) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by push_cast; exact hl'⟩)
      omega
    · exact hu

/-- A view at a star center: the move seen at depth `r` of the central half along edge `i : J`
depends only on the exterior branches at depths strictly below `r`. -/
abbrev View (J M : Type*) := J → (r : ℕ) → (Fin r → J → M) → M

/-- The opposing half played against exterior branch `i` under joint moves `u`. -/
def center (c : View J M) (u : ℕ → J → M) (i : J) : ℕ → M :=
  fun r => c i r (before u r)

/-- Exterior branch `i`'s move sequence under joint moves `u`. -/
def branch (u : ℕ → J → M) (i : J) : ℕ → M := fun r => u r i

/-- Join first-player exterior strategies around a side-1 center (Appendix A.3). -/
theorem join_first (c : View J M) (σ : J → First M) :
    ∃ u : ℕ → J → M, ∀ i, branch u i = againstSecond (σ i) (center c u i) := by
  let F := fun (r : ℕ) (t : Fin r → J → M) (i : J) =>
    σ i r (fun j => c i j.val (fun l => t ⟨l.val, by omega⟩))
  obtain ⟨u, hu⟩ := simultaneous F
  exact ⟨u, fun i => funext fun r => congrFun (hu r) i⟩

/-- Join second-player exterior strategies around a side-0 center (Appendix A.3). -/
theorem join_second (c : View J M) (τ : J → Second M) :
    ∃ u : ℕ → J → M, ∀ i, branch u i = againstFirst (τ i) (center c u i) := by
  let F := fun (r : ℕ) (t : Fin r → J → M) (i : J) =>
    τ i r (fun j => c i j.val (fun l => t ⟨l.val, by omega⟩))
  obtain ⟨u, hu⟩ := simultaneous F
  exact ⟨u, fun i => funext fun r => congrFun (hu r) i⟩

end EdgeGame
end Paper3
