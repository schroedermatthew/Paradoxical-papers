import Paper7.CappedSpectrum
import Paper7.StonePack
import Mathlib.Dynamics.Minimal
import Mathlib.Topology.Perfect
import Mathlib.GroupTheory.FreeGroup.Basic

/-! # Paper 7, §7.6. Specializing the two external realization inputs

Both literature results are explicit hypotheses. From Wehrung we use
unitarity and just the halves supplied by normal divisibility. From
Boldrini and Prasad we use the pointed realization restricted to
multiples of the whole space, after passage to the dense subgroup.
The packing conclusion concerns clopen pieces only.
-/

open Set TopologicalSpace
namespace Paper7.Capped

/-- The part of [Weh05, Corollary 2.7] used in the construction. -/
def WehrungInput : Prop :=
  ∀ (A : Type) [AddCommMonoid A], Conical A → Simple A →
    ∃ (M : Type) (_ : AddCommMonoid M) (e : A →+ M), Cone M ∧ Unitary e

/-- Topological freeness leaves room for points with stabilizers. -/
def CantorAction (X : Type) [TopologicalSpace X] [MulAction (FreeGroup ℕ) X] :=
  Nonempty X ∧ CompactSpace X ∧ MetrizableSpace X ∧ ZeroDimensionalSpace X ∧ PerfectSpace X ∧
    ContinuousConstSMul (FreeGroup ℕ) X ∧ MulAction.IsMinimal (FreeGroup ℕ) X ∧
    ∀ g : FreeGroup ℕ, g ≠ 1 → interior {x : X | g • x = x} = ∅

/-- [BP26, Theorems 5.3, 5.5, 6.1, 6.11, Remark 5.4 and Lemma 4.7],
in the form needed on the cyclic submonoid of a pointed cone. -/
def PointedInput : Prop :=
  ∀ (M : Type) [AddCommMonoid M] [Countable M] (u : M), Pointed u →
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : MulAction (FreeGroup ℕ) X),
      CantorAction X ∧
      (∀ i j : ℕ, Stone.Pack (FreeGroup ℕ) (univ : Set X) i j ↔ Below (i • u) (j • u)) ∧
      (∀ i j : ℕ, ClopenEquiv (FreeGroup ℕ) X i j ↔ i • u = j • u)

/-- Full comparison and equality tables in the clopen order. -/
def Realizes (n : ℕ) (X : Type) [TopologicalSpace X] [MulAction (FreeGroup ℕ) X] :=
  CantorAction X ∧
    (∀ i j : ℕ, Stone.Pack (FreeGroup ℕ) (univ : Set X) i j ↔ i ≤ j ∨ n ≤ j) ∧
    (∀ i j : ℕ, ClopenEquiv (FreeGroup ℕ) X i j ↔ min i n = min j n)

theorem Realizes.threshold {n : ℕ} {X : Type} [TopologicalSpace X] [MulAction (FreeGroup ℕ) X]
    (r : Realizes n X) (k : ℕ) :
    (Stone.Pack (FreeGroup ℕ) (univ : Set X) (k+1) k ↔ n ≤ k) ∧
    (ClopenEquiv (FreeGroup ℕ) X (k+1) k ↔ n ≤ k) := by
  rw [r.2.1,r.2.2]
  omega

theorem clopen_threshold (w : WehrungInput) (bp : PointedInput) (n : ℕ) (hn : 2 ≤ n) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : MulAction (FreeGroup ℕ) X), Realizes n X := by
  obtain ⟨M,_,e,c,u⟩ := w (Seed n) (Seed.conical n) (Seed.simple n)
  obtain ⟨S,j,small,_,_,pt,spec⟩ := countable_seed hn c u.reflects
  obtain ⟨X,t,a,space,ord,eq⟩ := bp S (j (Seed.gen n)) pt
  exact ⟨X,t,a,space,fun i j => (ord i j).trans (spec.order i j),
    fun i j => (eq i j).trans (spec.equality i j)⟩

end Paper7.Capped