import Paper2.Martin
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Paper 7, §14.4. Marks's partition game

The argument in Mar17, Lemmas 2.5 and 2.8, works with one bit per
round. The schedule need only be injective. Digits at unused rounds
are ignored. One player's simultaneous strategies would otherwise
produce a point outside every cell of the partition.
-/

noncomputable section
open Paper2.EdgeGame Function Set Classical
namespace Paper7.MarksGame

structure Schedule (D I : Type) where
  time : D → ℕ
  unique : Injective time
  owner : D → I

namespace Schedule
variable {D I : Type} (S : Schedule D I)

def read (i : I) (a b : Play ℕ) (d : D) : Bool :=
  decide ((if S.owner d = i then a else b) (S.time d) ≠ 0)

theorem read_measurable (i : I) : Measurable (uncurry (S.read i)) := by
  apply Measurable.of_eval
  intro d
  have m : Measurable (fun t : ℕ => decide (t ≠ 0)) := measurable_of_countable _
  unfold uncurry read
  by_cases e : S.owner d = i
  · simp only [ite_eq_left e]
    exact m.comp ((measurable_pi_apply _).comp measurable_fst)
  · simp only [ite_eq_right e]
    exact m.comp ((measurable_pi_apply _).comp measurable_snd)

/-- Player II can force one cell even when the corresponding player I
controls all bits belonging to its index. -/
theorem force (p : (D → Bool) → I) (hp : ∀ i, MeasurableSet {z | p z = i}) :
    ∃ i : I, ∃ τ : Second ℕ, ∀ a, p (S.read i a (againstFirst τ a)) = i := by
  have play (i : I) :
      (∃ σ : First ℕ, ∀ b, p (S.read i (againstSecond σ b) b) ≠ i) ∨
      (∃ τ : Second ℕ, ∀ a, p (S.read i a (againstFirst τ a)) = i) := by
    let A := {u | p (uncurry (S.read i) (splitPlay u)) ≠ i}
    have m : MeasurableSet A := ((hp i).preimage
      ((S.read_measurable i).comp measurable_splitPlay)).compl
    rcases borelDeterminacy A m with ⟨σ,h⟩|⟨τ,h⟩
    · refine Or.inl ⟨firstOfHistory σ,fun b => ?_⟩
      simpa only [A,mem_ofPred_eq,split_interleave,uncurry] using h _ (follows_first σ b)
    · refine Or.inr ⟨secondOfHistory τ,fun a => ?_⟩
      simpa only [A,mem_ofPred_eq,split_interleave,uncurry,not_not] using
        h _ (follows_second τ a)
  by_contra e
  choose σ win using fun i => (play i).resolve_right fun h => e ⟨i,h⟩
  let J : ℕ → I := fun k => if h : ∃ d, S.time d = k then S.owner h.choose
    else p (fun _ => false)
  have own (d : D) : J (S.time d) = S.owner d := by
    have h : ∃ v, S.time v = S.time d := ⟨d,rfl⟩
    unfold J
    rw [dite_eq_left h,S.unique h.choose_spec]
  obtain ⟨u,hu⟩ := simultaneous (J := Unit) (M := ℕ)
    (fun r prev _ => σ (J r) r (fun j => prev j ()))
  let b := fun r => u r ()
  let y := fun d => decide (b (S.time d) ≠ 0)
  apply win (p y) b
  suffices S.read (p y) (againstSecond (σ (p y)) b) b = y by rw [this]
  funext d
  unfold read
  split
  · rename_i eq
    have h := congrFun (hu (S.time d)) ()
    rw [own,eq] at h
    exact congrArg (fun k : ℕ => decide (k ≠ 0)) h.symm
  · rfl

end Schedule
end Paper7.MarksGame
