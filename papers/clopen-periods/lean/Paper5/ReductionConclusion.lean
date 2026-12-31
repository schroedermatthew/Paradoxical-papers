import Paper5.ReductionInitial
import Paper5.ReductionStages
import Paper5.TwoForestsModels

/-!
# Stage-by-stage reduction of Theorem D

The free subgroup case needs the finite-stage divisibility of §13.
In the other case, each new stage must admit a flow parametrized by
the same free period model. Its graph into the product with that model
then proves the required divisibility. Both cases use the same
clopen-return induction.
-/

namespace Paper5.Reduction
open Paper1

variable (G : Type) [Group G]

/-- The finite stages with the common-ray divisibility in §13. -/
def FreeStages : Prop :=
  ∀ (φ : FreeGroup Bool →* G), Function.Injective φ → ∀ k : ℕ, 2 ≤ k →
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : Nonempty Z) (_ : CompactSpace Z)
      (_ : TopologicalSpace.MetrizableSpace Z) (_ : ZeroDimensionalSpace Z)
      (_ : MulAction G Z) (_ : ContinuousConstSMul G Z)
      (S : Finset G) (M : ℤ) (Y : Set (Stage S k M)),
      IsFreeAction G Z ∧ (∀ s ∈ S, s⁻¹ ∈ S) ∧ Retains Z Y

/-- The single-stage insertion problem for the one-ended case in §14.
An initial flow with slack is supplied by the reduction. -/
def RepairStages : Prop :=
  NoFree G → ∀ (Z : Type) [TopologicalSpace Z] [IsCantor Z]
    [MulAction G Z] [ContinuousConstSMul G Z], IsFreeAction G Z →
    ∀ (k : ℕ), 2 ≤ k → period G Z = k →
    ∀ (S : Finset G) (M : ℤ) (p : C(Z,Space S k M)), Initial S k M p →
      ∃ Y : Set (Stage S k M), Y.Nonempty ∧ Advances Y ∧
        ∀ A ∈ Y, IsClosed (A : Set (Space S k M)) ∧
          ∃ q : C(Z,A), ∀ (g : G) z, q (g • z) = g • q z

variable {G} [Countable G]

theorem repair_base (h : ¬IsAmenable G) (no : NoFree G)
    (b : Arrows.Models G (fun k d => d = k)) (steps : RepairStages G)
    {k : ℕ} (hk : 2 ≤ k) : BasePair G k := by
  obtain ⟨X,_,_,_,_,_,_,_,_,_,models⟩ := b
  obtain ⟨Z,_,_,_,_,_,_,hf,hp,_,_⟩ := models k (by omega)
  obtain ⟨S,M,p,hi⟩ := initial h no hp
  obtain ⟨Y,hn,ha,hy⟩ := steps no Z hf k hk hp S M p hi
  apply from_stages hf hi.graph.symm (Y := Y)
  refine ⟨hn,ha,fun A hA => ?_⟩
  obtain ⟨cl,q,hq⟩ := hy A hA
  exact ⟨cl,⟨_,(q (Classical.arbitrary Z)).property⟩,stage_dvd hp q hq⟩

/-- The only inputs beyond the individual periods supplied by Theorem B
are the two finite-stage constructions. -/
theorem theoremD_of_stages (h : ¬IsAmenable G) (b : Arrows.Models G (fun k d => d = k))
    (free : FreeStages G) (repair : RepairStages G) (k : ℕ) :
    Model G k ∧ (0 < k → Subshift G k) := by
  have : Infinite G := infinite h
  by_cases hz : k = 0
  · subst k
    exact ⟨infinite_model G,fun hk => (Nat.lt_irrefl _ hk).elim⟩
  have base : BasePair G k := by
    by_cases hk : k = 1
    · exact hk.symm ▸ base_one h
    by_cases no : NoFree G
    · exact repair_base h no b repair (by omega)
    obtain ⟨φ,hφ⟩ := Classical.byContradiction no
    obtain ⟨Z,_,_,_,_,_,_,_,S,M,Y,hf,hs,hy⟩ := free φ hφ k (by omega)
    exact from_stages hf hs hy
  exact ⟨base.model,fun _ => base.subshift⟩

end Paper5.Reduction
