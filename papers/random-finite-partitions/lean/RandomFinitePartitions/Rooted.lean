import RandomFinitePartitions.Residues

/-! # §5. Delete the edges at a random residue of the deeper endpoint -/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical unitInterval
noncomputable section
namespace RandomFinitePartitions.Example

variable {X : Type} {R : X → X → Prop}

structure Rooted (R : X → X → Prop) where
  h : X → ℕ
  p : X → X
  legal : ∀ x, h (p x)+1 = h x → R x (p x)
  edge : ∀ x y, R x y → (p x = y ∧ h y+1 = h x) ∨ (p y = x ∧ h x+1 = h y)

namespace Rooted
variable (T : Rooted R)

def top (n : ℕ) (u : I) (x : X) : X :=
  if _d : T.h (T.p x)+1 = T.h x then
    if cut n u (T.h x) then x else top n u (T.p x)
  else x
termination_by T.h x
decreasing_by omega

theorem test [MeasurableSpace X] (n : ℕ) (x : X) : Measurable fun u => T.top n u x := by
  suffices ∀ k, T.h x < k → Measurable fun u => T.top n u x by exact this _ (Nat.lt_succ_self _)
  intro k
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    intro l
    rw [show (fun u => T.top n u x) = fun u =>
      if T.h (T.p x)+1 = T.h x then (if cut n u (T.h x) then x else T.top n u (T.p x)) else x
      by funext u; rw [top]; simp only [dite_eq_ite]]
    by_cases e : T.h (T.p x)+1 = T.h x
    · simp only [ite_eq_left e]
      exact Measurable.ite (test_cut _ _).setOf measurable_const (ih _ (by omega))
    simp only [ite_eq_right e]
    exact measurable_const

theorem trace (n : ℕ) (u : I) (x : X) :
    T.h (T.top n u x) ≤ T.h x ∧
    (∀ d, T.h (T.top n u x) < d → d ≤ T.h x → ¬ cut n u d) := by
  rw [top]
  split
  · split
    · exact ⟨le_rfl,fun _ a b => (a.not_ge b).elim⟩
    next d h =>
      obtain ⟨l,b⟩ := trace n u (T.p x)
      refine ⟨by omega,fun j hj e => ?_⟩
      by_cases c : j = T.h x
      · rwa [c]
      exact b j hj (by omega)
  · exact ⟨le_rfl,fun _ a b => (a.not_ge b).elim⟩
termination_by T.h x
decreasing_by omega

theorem depth (n : ℕ) (u : I) (x : X) : T.h x - T.h (T.top n u x) ≤ 2^n := by
  obtain ⟨j,l,k,t⟩ := interval u n (T.h (T.top n u x))
  have := lt_of_not_ge (fun e => (T.trace n u x).2 j l e t)
  omega

theorem nested (m n : ℕ) (l : m ≤ n) (u : I) (x : X) :
    T.top n u (T.top m u x) = T.top n u x := by
  rw [top.eq_def T m]
  split
  · split
    · rfl
    next d h =>
      have no : ¬ cut n u (T.h x) := fun a => h (fun i e => a i (e.trans_le l))
      rw [nested m n l u (T.p x)]
      exact (by rw [top.eq_def T n u x,dite_eq_left d,ite_eq_right no])
  · rfl
termination_by T.h x
decreasing_by omega

theorem cuts (x y : X) (e : R x y) (n : ℕ) :
    volume.real {u | T.top n u x ≠ T.top n u y} = 1/2^n := by
  have cost (z : X) (a : T.h (T.p z)+1 = T.h z) :
      volume.real {u | T.top n u z ≠ T.top n u (T.p z)} = 1/2^n := by
    have eq (u) : T.top n u z ≠ T.top n u (T.p z) ↔ cut n u (T.h z) := by
      rw [top.eq_def T n u z,dite_eq_left a]
      split
      · next k =>
          exact ⟨fun _ => k,fun _ b => by
            have := (T.trace n u (T.p z)).1
            have := congrArg T.h b
            omega⟩
      · next h => simp [h]
    simp_rw [eq]
    exact probability _ _
  rcases T.edge _ _ e with ⟨rfl,a⟩|⟨rfl,a⟩
  · exact cost _ a
  · simp_rw [ne_comm (a := T.top n _ (T.p y))]
    exact cost _ a

variable [MeasurableSpace X] {E : Setoid X} {B : Geometry E}

theorem near (g : GraphBalls B R) (n : ℕ) (u : I) (x : X) :
    T.top n u x ∈ B.W (T.h x - T.h (T.top n u x)) x := by
  rw [top]
  split
  · split
    · exact B.self _ _
    next d _ =>
      have l := (T.trace n u (T.p x)).1
      exact B.mono (by omega) (B.triangle (g.edge _ _ (T.legal x d)) (near g n u (T.p x)))
  · exact B.self _ _
termination_by T.h x
decreasing_by omega

theorem diameter (g : GraphBalls B R) (n : ℕ) (u : I) (x y : X)
    (e : T.top n u x = T.top n u y) : y ∈ B.W (2^(n+1)) x := by
  have a := B.mono (T.depth n u x) (T.near g n u x)
  rw [e] at a
  rw [pow_succ,mul_two]
  exact B.triangle a (B.symm (B.mono (T.depth n u y) (T.near g n u y)))

end Rooted
end RandomFinitePartitions.Example
