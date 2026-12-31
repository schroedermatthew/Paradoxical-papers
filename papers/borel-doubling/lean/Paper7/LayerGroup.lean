import Paper7.LayerGroupSplit
import Paper7.LayerShift

/-! # Paper 7, §14.3. The countable group for the cyclic layers -/

noncomputable section
open Function Monoid
namespace Paper7.Layer

/-- The group of the construction, on words in `n + 1` letters. -/
abbrev TreeGroup (n : ℕ) := BranchGroup (Fin (n+1)) (Cyclic n)

theorem treeGroup_countable (n : ℕ) [NeZero n] : Countable (TreeGroup n) :=
  inferInstance

def selfSimilar (n : ℕ) :
    CoprodI (fun _ : Fin (n+1) => Cyclic n × TreeGroup n) ≃* TreeGroup n :=
  BranchGroup.equiv _ _

variable {n : ℕ}

/-- The factor inclusion used to intertwine the shifts. -/
abbrev branchMap (i : Fin (n+1)) : Cyclic n × TreeGroup n →* TreeGroup n :=
  BranchGroup.branch i

theorem selfSimilar_of (i : Fin (n+1)) (p : Cyclic n × TreeGroup n) :
    selfSimilar n (CoprodI.of (i := i) p) = branchMap i p :=
  BranchGroup.equiv_single i p

theorem branchMap_injective (i : Fin (n+1)) : Injective (branchMap i) :=
  BranchGroup.branch_injective i

theorem selfSimilar_lift (n : ℕ) :
    Bijective (CoprodI.lift (M := fun _ : Fin (n+1) => Cyclic n × TreeGroup n) branchMap) :=
  (selfSimilar n).bijective

/-- The generator indexed by `i :: w`. -/
def letter (i : Fin (n+1)) (w : List (Fin (n+1))) : TreeGroup n :=
  BranchGroup.vertex i w (Multiplicative.ofAdd (1 : ZMod n))

theorem letter_order (i : Fin (n+1)) (w : List (Fin (n+1))) :
    orderOf (letter i w) = n := by
  rw [letter,orderOf_injective _ (BranchGroup.vertex_injective i w),
    orderOf_ofAdd_eq_addOrderOf,ZMod.addOrderOf_one]

theorem letter_prefix (i : Fin (n+1)) {w v : List (Fin (n+1))} (h : w <+: v) :
    Commute (letter i w) (letter i v) := BranchGroup.commute i h _ _

theorem letter_below (i j : Fin (n+1)) (w : List (Fin (n+1))) :
    branchMap i (1,letter j w) = letter i (j :: w) := by
  rw [branchMap,BranchGroup.branch_below,letter,letter,BranchGroup.below_vertex]

theorem letter_power [NeZero n] (i : Fin (n+1)) (w : List (Fin (n+1))) (a : Cyclic n) :
    letter i w ^ a.toAdd.val = BranchGroup.vertex i w a := by
  rw [letter,← map_pow,← ofAdd_nsmul,Nat.smul_one_eq_cast,ZMod.natCast_zmod_val]
  rfl

/-- Thus the cyclic multiplication tables used in the presentation
introduce no additional generators. -/
theorem letter_generates (n : ℕ) [NeZero n] :
    Subgroup.closure (Set.range (fun p : Fin (n+1) × List (Fin (n+1)) =>
      letter p.1 p.2)) = ⊤ := by
  let S := Subgroup.closure (Set.range (fun p : Fin (n+1) × List (Fin (n+1)) =>
    letter p.1 p.2))
  have all (i : Fin (n+1)) (w : List (Fin (n+1))) (a : Cyclic n) :
      BranchGroup.vertex i w a ∈ S := by
    rw [← letter_power]
    exact S.pow_mem (Subgroup.subset_closure ⟨(i,w),rfl⟩) _
  apply top_unique
  intro x _
  apply PresentedGroup.generated_by _ S _ x
  rintro ⟨i,w,a⟩
  exact all i w a

end Paper7.Layer
