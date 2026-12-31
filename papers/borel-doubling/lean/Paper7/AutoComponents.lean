import Paper7.AutoOrbit

/-!
# Paper 7, §9.1. One trajectory per forest component

For a parent map, the component relation is meeting of forward paths. For
a bijection this same relation is membership in a common two-sided orbit.
We prove equality of the two relations by tracking the first vertex reached
from each port. In particular the traversal never partitions a component
into several infinite orbits.
-/

noncomputable section
namespace Paper7.Auto
open Port Pairing

variable {I X : Type}

/-- Forward paths meet. -/
def Meet (f : X → X) (x y : X) : Prop := ∃ m n : ℕ, f^[m] x = f^[n] y

namespace Meet

variable {f g : X → X} {x y z : X}

theorem refl (x : X) : Meet f x x := ⟨0,0,rfl⟩
theorem edge (x : X) : Meet f x (f x) := ⟨1,0,rfl⟩

theorem symm (h : Meet f x y) : Meet f y x := by
  obtain ⟨m,n,h⟩ := h
  exact ⟨n,m,h.symm⟩

theorem trans (h : Meet f x y) (h' : Meet f y z) : Meet f x z := by
  obtain ⟨m,n,h⟩ := h
  obtain ⟨i,j,h'⟩ := h'
  refine ⟨i+m,n+j,?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, h, ← h',
    ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm i n]

theorem lift (h : Meet f x y) (he : ∀ x, Meet g x (f x)) : Meet g x y := by
  have hx : ∀ x n, Meet g x (f^[n] x) := by
    intro x n
    induction n with
    | zero => exact refl x
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (he _)
  obtain ⟨m,n,h⟩ := h
  exact (hx x m).trans (by rw [h]; exact (hx y n).symm)

/-- The undirected forest represented by the parent pointers. -/
def graph (f : X → X) : SimpleGraph X where
  Adj x y := x ≠ y ∧ (f x = y ∨ f y = x)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem iff_reachable : Meet f x y ↔ (graph f).Reachable x y := by
  constructor
  · have hx : ∀ x n, (graph f).Reachable x (f^[n] x) := by
      intro x n
      induction n with
      | zero => exact ⟨.nil⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        apply ih.trans
        by_cases h : f^[n] x = f (f^[n] x)
        · rw [← h]
        exact ⟨.cons ⟨h,Or.inl rfl⟩ .nil⟩
    rintro ⟨m,n,h⟩
    exact (hx x m).trans (by rw [h]; exact (hx y n).symm)
  · rintro ⟨p⟩
    induction p with
    | nil => exact refl _
    | cons h _ ih =>
      refine Meet.trans ?_ ih
      rcases h.2 with h | h
      · rw [← h]; exact edge _
      · rw [← h]; exact (edge _).symm

end Meet

namespace Tree

variable [Fintype I] [LinearOrder I] (T : Tree I X)

/-- The vertex reached after the next nonempty traversal segment. -/
def exitVertex (z : State I X) : X := (T.seek (T.budget z) z).1

theorem exit_segment {z : State I X} (hz : T.good z) :
    T.Segment z (T.exitVertex z,here) := by
  have he := T.seek_here _ z hz (le_refl (T.budget z))
  rw [show (T.exitVertex z,here) = T.seek (T.budget z) z from Prod.ext rfl he.symm]
  exact T.seek_segment _ _

theorem exit_step {z : State I X} (hz : T.good z) :
    Meet T.next (T.exitVertex z) (T.exitVertex (T.step z)) := by
  by_cases h : (T.step z).2 = here
  · have he : T.step z = (T.exitVertex z,here) :=
      (Segment.one (U := T) z).unique h (T.exit_segment hz) rfl
    rw [he]
    exact Meet.edge _
  · have he : (T.exitVertex z,here) = (T.exitVertex (T.step z),here) :=
      (T.exit_segment hz).unique rfl (.more h (T.exit_segment (T.step_good hz))) rfl
    have h' := congrArg Prod.fst he
    change T.exitVertex z = T.exitVertex (T.step z) at h'
    rw [h']
    exact Meet.refl _

def sameExit (x : X) (z : State I X) : Prop :=
  T.good z ∧ Meet T.next x (T.exitVertex z)

theorem sameExit_closed (x : X) (z : State I X) (hz : T.sameExit x z) :
    T.sameExit x (T.step z) :=
  ⟨T.step_good hz.1,hz.2.trans (T.exit_step hz.1)⟩

theorem local_meet (x : X) {u : Port I} (hu : T.good (x,u)) :
    Meet T.next (T.exitVertex (x,up)) (T.exitVertex (x,u)) :=
  (T.from_up (T.sameExit _) (T.sameExit_closed _) x
    ⟨up_mem _,Meet.refl _⟩ u hu).2

theorem parent_meet (x : X) : Meet T.next x (T.f x) := by
  have h : T.sameExit (T.next x) (x,here) := ⟨here_mem _,Meet.refl _⟩
  have he := T.climb _ (T.sameExit_closed _) x here h.1 h
  have ha := T.local_meet (T.f x) he.1
  have hb := T.local_meet (T.f x) (u := here) (here_mem _)
  exact (Meet.edge x).trans (he.2.trans (ha.symm.trans (hb.trans (Meet.edge _).symm)))

theorem step_meet {z : State I X} (hz : T.good z) : Meet T.f z.1 (T.step z).1 := by
  obtain ⟨x,u⟩ := z
  have h : T.spin x u ∈ wheel (T.slots x) := T.spin_good _ hz
  change Meet T.f x (T.jump (x,T.spin x u)).1
  cases he : T.spin x u with
  | here => exact Meet.refl _
  | up => exact Meet.edge _
  | child i =>
    rw [he,child_mem] at h
    change Meet T.f x ((T.g i).symm x)
    have h' := (Meet.edge (f := T.f) ((T.g i).symm x)).symm
    rwa [show T.f ((T.g i).symm x) = x from parent_of_input h] at h'

theorem next_meet (x : X) : Meet T.f x (T.next x) := by
  have aux : ∀ z y : State I X, T.Segment z y → T.good z → Meet T.f z.1 y.1 := by
    intro z y h hg
    induction h with
    | one => exact T.step_meet hg
    | more _ _ ih => exact (T.step_meet hg).trans (ih (T.step_good hg))
  exact aux _ _ (T.next_segment x) (here_mem _)

/-- Two vertices are on the same two-sided traversal orbit exactly when
they belong to the same parent-forest component. -/
theorem one_orbit (x y : X) : Meet T.next x y ↔ (Meet.graph T.f).Reachable x y := by
  rw [← Meet.iff_reachable]
  exact ⟨fun h => h.lift T.next_meet, fun h => h.lift T.parent_meet⟩

end Tree
end Paper7.Auto

