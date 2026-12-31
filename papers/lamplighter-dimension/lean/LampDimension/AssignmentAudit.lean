import LampDimension.Assignment
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! # §2. Axiom checks and a one-point test with a zero-probability label -/

noncomputable section
open scoped Classical
open Set MeasureTheory
namespace LampDimension.Local



#print axioms block
#print axioms splice_average
#print axioms palette
#print axioms measurable_rate
#print axioms finite_choices
#print axioms one_stage
#print axioms lemma1

namespace Checks

def singletonList (x : Unit) : Finset Unit := {x}

theorem listed : Listed singletonList :=
  ⟨fun _ => id,fun _ => measurable_id,fun _ => measurable_of_countable _,
    fun _ _ h => ⟨0,(Finset.mem_singleton.mp h).symm⟩⟩

/-- Rejecting the unused label is a genuine nonempty test with initial
probability zero. The theorem applies without a full-support hypothesis. -/
example : ∃ f : Unit → Bool, Measurable f ∧ ∀ x, f x ≠ true := by
  let ν := Measure.dirac false
  let A (_ : Unit) (f : Unit → Bool) := f () = true
  have small (x : Unit) : prob ν singletonList A x = 0 := by
    let j : ↥(singletonList x) := ⟨(),by simp [singletonList]⟩
    have z : ν {true} = 0 := by simp [ν]
    have e : {w | A x (fill (singletonList x) w)} =
        Function.eval j ⁻¹' ({true} : Set Bool) := by
      ext w
      simp only [A,fill,dite_eq_left (show () ∈ singletonList x from j.prop),mem_ofPred_eq,
        mem_preimage,Function.eval,mem_singleton_iff,j]
    rw [prob,Measure.real,e,Measure.pi_eval_preimage_null (fun _ : ↥(singletonList x) => ν) z]
    simp
  obtain ⟨f,m,h⟩ := lemma1 ν singletonList singletonList singletonList A listed listed listed
    (by simp [singletonList]) (by simp [singletonList]) (by simp [singletonList])
    (fun x _ _ e => by unfold A; rw [e (by simp [singletonList] : () ∈ (↑(singletonList x) : Set Unit))])
    (fun _ _ => measurable_of_countable _) (N := 1) (K := 1) (by decide) (by decide)
    (by simp [singletonList]) (by simp [singletonList]) (by simp [small])
  exact ⟨f,m,fun x => by cases x; exact h ()⟩

/-- With an empty support the always-true event violates the probability
bound. Allowing it would make avoidance impossible. -/
example : prob (Measure.dirac false) (fun _ : Unit => ∅) (fun _ _ => True) () = 1 ∧
    ¬ ∃ f : Unit → Bool, Measurable f ∧ ∀ _ : Unit, ¬ True := by
  constructor
  · simp [prob]
  rintro ⟨_,_,h⟩
  exact h () trivial

end Checks

end LampDimension.Local
