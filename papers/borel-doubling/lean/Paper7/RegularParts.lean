import Paper7.TreeResidual
import Paper7.TreePeriod
import Paper7.ArrayForest
import Paper7.ExceptionalTheorem

/-! # Paper 7, §13.3. The input to the category matching theorem

The two graphs have different degrees. We need the same expansion
constant on both and a Borel relation on a Polish invariant subspace.
-/

noncomputable section
open Set Function Classical SimpleGraph
open Paper7.Arrays.Example (Γ T)
open Paper7.Threshold Paper7.TreeGame
namespace Paper7.Comeager

theorem rigidTrees_large {n : ℕ} (hn : 2 ≤ n) :
    IsGδ (rigidTrees n) ∧ Dense (rigidTrees n) ∧ IsMeagre (rigidTrees n)ᶜ :=
  rigid_large_of_dense (moved_or_inactive hn)

variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [MulAction (Γ n) Y] [ContinuousConstSMul (Γ n) Y]

/-- Regular forests on the two invariant subspaces of the paper. -/
def RegularPart (n q : ℕ) (Y : Type) [TopologicalSpace Y] [MulAction (Γ n) Y] : Prop :=
  ∃ (Z : Set Y) (inv : ∀ g : Γ n, ∀ y : Y, y ∈ Z → g • y ∈ Z),
    IsGδ Z ∧ Dense Z ∧ IsMeagre Zᶜ ∧
      (letI := action Z inv
       (graph n Z).IsAcyclic ∧ ∃ _ : (graph n Z).LocallyFinite,
         (graph n Z).IsRegularOfDegree q)

theorem regular_parts (hn : 2 ≤ n) :
    RegularPart n (2*n+1) (X n) ∧ RegularPart n (4*n+1) (T n) := by
  obtain ⟨gt,dt,mt⟩ := rigidTrees_large hn
  obtain ⟨ga,da,ma⟩ := freeArrays_large hn
  exact ⟨⟨_,rigidTrees_inv,gt,dt,mt,tree_forest n,tree_regular n⟩,
    ⟨_,freeArrays_inv,ga,da,ma,array_forest n⟩⟩

/-- Borel adjacency after restriction. -/
theorem graph_borel [T2Space Y] [SecondCountableTopology Y] (Z : Set Y)
    (inv : ∀ g : Γ n, ∀ y : Y, y ∈ Z → g • y ∈ Z) :
    letI := action Z inv
    MeasurableSet {p : Z × Z | (graph n Z).Adj p.1 p.2} := by
  let := action Z inv
  let U := fun i : Palette n =>
    {p : Z × Z | generator i • p.1.val = p.2.val}
  have closed (i) : IsClosed (U i) :=
    isClosed_eq ((continuous_const_smul _).comp (continuous_subtypeVal.comp continuous_fst))
      (continuous_subtypeVal.comp continuous_snd)
  have e : {p : Z × Z | (graph n Z).Adj p.1 p.2} =
      {p : Z × Z | p.1 ≠ p.2} ∩ ⋃ i, U i := by
    ext p
    constructor
    · intro h
      obtain ⟨i,hi⟩ := read_edge (show (graph n Z).Adj p.1 p.2 from h).symm
      exact ⟨h.1,mem_iUnion.mpr ⟨i,congrArg Subtype.val hi⟩⟩
    · rintro ⟨hne,h⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact ⟨hne,i,Or.inl (Subtype.ext hi)⟩
  rw [e]
  exact (isOpen_ne_fun continuous_fst continuous_snd).measurableSet.inter
    (MeasurableSet.iUnion fun i => (closed i).measurableSet)

end Paper7.Comeager
