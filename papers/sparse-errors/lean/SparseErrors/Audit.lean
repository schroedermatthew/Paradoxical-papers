import SparseErrors.Main
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! Checks for Sections 1, 3 and 4. A sample with repetitions, a sharp
    cardinal inequality, and the full hypotheses of the conditional theorems. -/

namespace SparseErrors
open scoped Classical Pointwise
open Filter Topology MeasureTheory

#print axioms sum_first
#print axioms IsTransfer.outgoing
#print axioms IsTransfer.incoming
#print axioms IsTransfer.expansion
#print axioms lemma3
#print axioms expansion_of_stages
#print axioms theoremA_of_stages
#print axioms LeftFolner.enlarged
#print axioms theoremB_a
#print axioms Stages.uniform
#print axioms IsTransfer.measure_le
#print axioms Stages.stage_measure
#print axioms Stages.error_null
#print axioms Stages.finite_hits
#print axioms theoremB_b
#print axioms Enlargement.round
#print axioms Enlargement.stages
#print axioms theoremsAB_of_enlargement

namespace Audit
noncomputable section

local instance : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
local instance : DecidableEq ℤˣ := fun a b => Classical.propDecidable (a = b)

/-- Two moves with the same image. The single ordered pair carries one unit. -/
noncomputable def both : Finset ℤˣ := {1, -1}

theorem unit_transfer : IsTransfer both (Set.univ : Set Unit) Set.univ 1 (fun _ _ => 1) := by
  have hne : both.Nonempty := ⟨1, by simp [both]⟩
  refine ⟨Nat.zero_lt_one, Set.Subset.rfl, fun _ _ => zero_le_one, ?_, ?_, ?_⟩
  · exact fun _ _ _ => ⟨trivial, trivial, 1, by simp [both], Subsingleton.elim ..⟩
  · intro x
    have he : (fun l : ℤˣ => l • x) = fun _ => () := funext fun _ => Subsingleton.elim ..
    rw [he, Finset.image_const hne]
    simp
  · intro y
    have he : (fun l : ℤˣ => l⁻¹ • y) = fun _ => () := funext fun _ => Subsingleton.elim ..
    rw [he, Finset.image_const hne]
    simp

example : (∑ l ∈ both, share both (fun _ _ : Unit => (1 : ℝ)) l (l⁻¹ • ())) ≤ 1 := by
  simpa using unit_transfer.incoming ()

example : 1 * visits Set.univ both (fun g => g • ()) ≤
    visits Set.univ (both * both) (fun g => g • ()) := lemma3 unit_transfer both ()

/-- Counting a unit separately for each realizing move would double the load. -/
example : ¬ (∑ _ ∈ both, (1 : ℝ)) ≤ 1 := by
  have h : (1 : ℤˣ) ≠ -1 := by
    intro h
    have he := congrArg (fun u : ℤˣ => (u : ℤ)) h
    simp at he
  simp [both, h]

/-- Even with two available moves a factor of two in (1) is impossible here. -/
example : ¬ ∃ m, IsTransfer both (Set.univ : Set Unit) Set.univ 2 m := by
  rintro ⟨m, hm⟩
  have h := hm.expansion {()} (Set.subset_univ _)
  have he : (fun l : ℤˣ => l • ()) = fun _ => () := funext fun _ => Subsingleton.elim ..
  rw [Finset.smul_singleton, he, Finset.image_const (show both.Nonempty from
    ⟨1, by simp [both]⟩)] at h
  simp at h

/-- A finite exhaustion with every prescribed set equal to the space. -/
noncomputable def trivialStages : Stages Unit (fun _ => (Set.univ : Set Unit)) where
  R := fun _ _ _ => True
  T := fun _ => {1}
  L := fun _ => {1}
  D := fun _ => {1}
  whole := rfl
  sets := fun _ => MeasurableSet.univ
  eqv := fun _ => ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  borel := fun _ => MeasurableSet.univ
  inc := fun _ _ _ _ _ _ => trivial
  moves := fun _ _ _ _ => ⟨1, Finset.mem_singleton_self _, Subsingleton.elim ..⟩
  tests := monotone_const
  exhaustive := fun g => ⟨0, Finset.mem_singleton.mpr (Subsingleton.elim ..)⟩
  oneT := fun _ => Finset.mem_singleton_self _
  oneD := fun _ => Finset.mem_singleton_self _
  one := fun _ _ => Finset.mem_singleton_self _
  transfer := by
    intro n hn i _
    refine ⟨fun _ _ => 0, ⟨hn, Set.subset_univ _, fun _ _ => le_rfl, ?_, ?_, ?_⟩,
      measurable_const, ⟨{0}, fun _ _ => ⟨0, Finset.mem_singleton_self _, by simp⟩⟩⟩
    · simp
    · simp [errors]
    · intro y
      simp

def same : Bounds Unit := ⟨fun D _ _ => D, fun _ _ _ => {1}⟩

/-- Lemma 2 holds for the one-element group. Keep the relation and send zero. -/
theorem simple_enlargement : Enlargement same Unit := by
  intro D r A _ T _ h hh
  have he : A ∩ errors r.rel T = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro x ⟨_, g, _, hbad⟩
    have hg : g = 1 := Subsingleton.elim ..
    rw [hg, one_smul] at hbad
    exact hbad (r.eqv.refl x)
  refine ⟨r, fun _ _ hxy => hxy, fun _ _ => 0, ?_⟩
  rw [he]
  refine ⟨⟨hh, Set.empty_subset _, fun _ _ => le_rfl, ?_, ?_, ?_⟩,
    measurable_const, ⟨{0}, fun _ _ => ⟨0, Finset.mem_singleton_self _, by simp⟩⟩⟩
  · simp
  · simp
  · intro y
    simp only [Finset.sum_const_zero]
    exact div_nonneg (by split <;> simp) (Nat.cast_nonneg _)

#check theoremsAB_of_enlargement simple_enlargement (fun _ => Set.univ) rfl
  (fun _ => MeasurableSet.univ)
#check theoremA_of_stages trivialStages
#check theoremB_b trivialStages
#check @lemma3
#check @theoremB_a

theorem one_folner : LeftFolner (fun _ => ({1} : Finset Unit)) := by
  refine ⟨fun _ => Finset.singleton_nonempty _, fun g => ?_⟩
  have he : g = 1 := Subsingleton.elim ..
  simp [boundary, he]

example : Tendsto (fun _ : ℕ => density (errors (unionRel trivialStages.R) ({1} : Finset Unit))
    ({1} : Finset Unit)) atTop (𝓝 0) :=
  trivialStages.uniform _ _ one_folner

example : Measure.dirac () (Set.univ ∩ agreement Unit (unionRel trivialStages.R)) = 1 := by
  refine (theoremB_b trivialStages).2.2.2.1 0 (Measure.dirac ()) (by simp) ?_
  intro g
  have he : g = 1 := Subsingleton.elim ..
  simpa [he, inside, Function.id_def] using (MeasurePreserving.id (Measure.dirac ()))

end
end Audit
end SparseErrors
