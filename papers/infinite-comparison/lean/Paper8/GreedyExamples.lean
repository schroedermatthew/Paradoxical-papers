import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Module.PUnit
import Mathlib.Tactic.CongrExclamation
import Paper8.Greedy

/-! §2. The point and move tests differ even on a singleton, and
replacing the strict comparison by a weak one fails for both tests. -/

open Finset Paper8.Greedy
open scoped Classical
noncomputable section
namespace Paper8.GreedyExamples

abbrev C4 := Multiplicative (ZMod 4)

def allMoves (_ : Unit) : Finset C4 := univ
def label (_ : Unit) (g : C4) : Bool := if g = 1 then true else false
def source (_ : Unit) : Set Unit := Set.univ
def target : Set Unit := Set.univ

private def u : C4 := Multiplicative.ofAdd (1 : ZMod 4)
private def v : C4 := Multiplicative.ofAdd (2 : ZMod 4)

/-- Every group element g occurs as a difference d⁻¹(dg) between
two nonidentity moves. At most one of u and v can equal g⁻¹. -/
theorem all_diffs (i j : Unit) : diffs allMoves label i j = univ := by
  apply eq_univ_iff_forall.mpr
  intro g
  have h : ∃ d : C4, d ≠ 1 ∧ d * g ≠ 1 := by
    by_cases he : u * g = 1
    · exact ⟨v,by decide,fun h' => (by decide : u ≠ v) (mul_right_cancel (he.trans h'.symm))⟩
    · exact ⟨u,by decide,he⟩
  obtain ⟨d,hd,hg⟩ := h
  exact mem_diffs.mpr ⟨d,mem_univ _,d*g,mem_univ _,
    by simp [label,hd,hg],inv_mul_cancel_left _ _⟩

/-- Every move fixes the point. The two target copies remain distinct. -/
theorem point_counts (j x : Unit) :
    (∑ i, (((diffs allMoves label i j).image fun g => g • x).filter
      fun y => y ∈ source i).card) = 1 ∧
    (((allMoves j).filter fun b => b • x ∈ target).image
      fun b => (label j b,b • x)).card = 2 := by
  have pts : (univ : Finset C4).image (fun g => g • x) = univ :=
    eq_univ_iff_forall.mpr fun y => mem_image.mpr ⟨1,mem_univ _,Subsingleton.elim _ _⟩
  have dest : (univ : Finset C4).image (fun b => (label j b,b • x)) = univ := by
    apply eq_univ_iff_forall.mpr
    rintro ⟨b,y⟩
    cases b
    · exact mem_image.mpr ⟨u,mem_univ _,Prod.ext (by simp [label, show u ≠ 1 by decide]) (Subsingleton.elim _ _)⟩
    · exact mem_image.mpr ⟨1,mem_univ _,Prod.ext (by simp [label]) (Subsingleton.elim _ _)⟩
  constructor
  · simp only [Fintype.sum_unique, all_diffs, pts, source, Set.mem_univ, filter_true,
      card_univ,Fintype.card_unit]
  · simp only [target, Set.mem_univ, filter_true, allMoves, dest,
      card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_unit,mul_one]

/-- Counting group elements instead gives a tie at four. -/
theorem move_counts (j x : Unit) :
    (∑ i, ((diffs allMoves label i j).filter fun g => g • x ∈ source i).card) = 4 ∧
    ((allMoves j).filter fun b => b • x ∈ target).card = 4 := by
  have hc : (univ : Finset C4).card = 4 := by
    rw [card_univ,Fintype.card_multiplicative,ZMod.card]
  constructor
  · simp only [Fintype.sum_unique,all_diffs,source,Set.mem_univ,filter_true,hc]
  · simp only [target,Set.mem_univ,filter_true,allMoves,hc]

theorem move_test_fails :
    ¬ (∀ j, ∀ x ∈ source j,
      (∑ i, ((diffs allMoves label i j).filter fun g => g • x ∈ source i).card) <
      ((allMoves j).filter fun b => b • x ∈ target).card) := by
  intro h
  have he := h () () (Set.mem_univ _)
  rw [(move_counts () ()).1,(move_counts () ()).2] at he
  exact (lt_irrefl _) he

/-- Lemma 1 applies via the strict inequality 1 < 2 in the point test. -/
theorem point_pieces : Pieces allMoves label source source target := by
  let : ContinuousConstSMul C4 Unit := ⟨fun _ => continuous_of_discreteTopology⟩
  apply lemma1_points allMoves label (A := source) (U := source) (fun _ => isCompact_univ) (fun _ => isOpen_univ)
    (fun _ => Set.Subset.rfl) (C := target) isCompact_univ isOpen_univ Set.Subset.rfl
  intro j x _
  obtain ⟨a,b⟩ := point_counts j x
  convert a.trans_lt ((by decide : 1 < (2:ℕ)).trans_eq b.symm) using 1 <;> congr!

def noMoves (_ : Unit) : Finset C4 := ∅

/-- With no moves both weak inequalities hold at the unique source
point, yet a cover by the allowed moves is impossible. -/
theorem weak_tests_fail :
    (∀ j, ∀ x ∈ source j,
      (∑ i, ((diffs noMoves label i j).filter fun g => g • x ∈ source i).card) ≤
      ((noMoves j).filter fun b => b • x ∈ target).card) ∧
    (∀ j, ∀ x ∈ source j,
      (∑ i, (((diffs noMoves label i j).image fun g => g • x).filter
        fun y => y ∈ source i).card) ≤
      (((noMoves j).filter fun b => b • x ∈ target).image fun b => (label j b,b • x)).card) ∧
    ¬ Pieces noMoves label source source target := by
  refine ⟨by simp [noMoves,Greedy.diffs],by simp [noMoves,Greedy.diffs],?_⟩
  rintro ⟨W,_,cover,_⟩
  obtain ⟨d,hd,_⟩ := cover () () (Set.mem_univ _)
  exact notMem_empty _ hd

end Paper8.GreedyExamples
