import RandomFinitePartitions.Forest
import RandomFinitePartitions.Rooted

/-! # §5. Choose a root per orbit and remove the first letter -/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical unitInterval
noncomputable section
namespace RandomFinitePartitions.Example

open Paper10

theorem rooting : Nonempty (Rooted R) := by
  let root (x : V) := (Quotient.mk E x).out
  have eq (x y : V) (e : R x y) : root x = root y :=
    congrArg Quotient.out (Quotient.sound (show E.r x y from ⟨1,Adjacency.edge e⟩))
  have h (x : V) := related (x := root x) (y := x) (Quotient.exact (Quotient.out_eq _))
  choose g m using h
  let d (x : V) := (g x).norm
  have step (x : V) (s : Γ) (a : s ∈ S) : g (s • x) = s * g x := by
    apply free.inj (x := root x)
    rw [mul_smul,m,eq x (s • x) (edge.mpr ⟨s,a,rfl⟩)]
    exact m _
  let A (x y) := R x y ∧ d y + 1 = d x
  have unique (x y z) (a : A x y) (b : A x z) : y = z := by
    obtain ⟨s,l,rfl⟩ := edge.mp a.1
    obtain ⟨t,k,rfl⟩ := edge.mp b.1
    have l' := a.2
    have k' := b.2
    unfold d at l' k'
    rw [step x s l] at l'
    rw [step x t k] at k'
    rw [letter_unique (g := g x) l k (by omega) (by omega)]
  let p (x) := if e : ∃ y, A x y then e.choose else x
  have parent (x y) (e : A x y) : p x = y := by
    have l : ∃ y, A x y := ⟨y,e⟩
    rw [show p x = l.choose from dite_eq_left l]
    exact unique x _ _ l.choose_spec e
  refine ⟨d,p,?_,?_⟩
  · intro x a
    unfold p at *
    by_cases b : ∃ y, A x y
    · rw [dite_eq_left b]
      exact b.choose_spec.1
    rw [dite_eq_right b] at a
    omega
  intro x y e
  obtain ⟨s,l,rfl⟩ := edge.mp e
  have t : d (s • x)+1 = d x ∨ d x+1 = d (s • x) := by
    unfold d
    rw [step _ _ l]
    exact change_one l _
  exact t.imp (fun k => ⟨parent _ _ ⟨e,k⟩,k⟩) (fun k => ⟨parent _ _ ⟨graph.symmetric _ _ e,k⟩,k⟩)

end RandomFinitePartitions.Example
