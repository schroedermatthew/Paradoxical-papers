import Paper7.SurplusFinite

/-!
# Paper 7, §9.1. Cyclic orders for traversing the finite pasts

Store the recursive order as a cyclic order of incident edges with one
additional place for the vertex itself. The parent port is the cut between
the last and first positions. Reading a turn in reverse exchanges first and
last. We use opposite orders of the children in the two orientations.
-/

noncomputable section

namespace Paper7.Auto
open Pairing

inductive Port (I : Type) where
  | up
  | here
  | child (i : I)
  deriving DecidableEq, Fintype

open Port

variable {I X : Type} [LinearOrder I]

/-- Start with the parent port, then the vertex itself, then its children. -/
def wheel (s : Finset I) : List (Port I) := up :: here :: (s.sort (· ≤ ·)).map child

@[simp] theorem up_mem (s : Finset I) : up ∈ wheel s := by simp [wheel]
@[simp] theorem here_mem (s : Finset I) : here ∈ wheel s := by simp [wheel]
@[simp] theorem child_mem (s : Finset I) (i : I) : child i ∈ wheel s ↔ i ∈ s := by simp [wheel]

theorem wheel_nodup (s : Finset I) : (wheel s).Nodup := by
  have h : Function.Injective (child (I := I)) := fun _ _ h => Port.child.inj h
  have hd := List.Nodup.map h (s.sort_nodup (· ≤ ·))
  simpa [wheel] using hd

def turn (s : Finset I) (p q : ℕ) : Equiv.Perm (Port I) :=
  if p < q then (wheel s).formPerm else (wheel s).formPerm.symm

theorem turn_cycle (s : Finset I) (p q : ℕ) :
    (turn s p q).IsCycleOn {u | u ∈ wheel s} := by
  unfold turn
  split
  · exact (wheel_nodup s).isCycleOn_formPerm
  · exact (wheel_nodup s).isCycleOn_formPerm.inv

theorem turn_up (s : Finset I) {p q : ℕ} (h : p < q) : turn s p q up = here := by
  rw [turn, ite_eq_left h]
  exact List.formPerm_apply_head _ _ _ (wheel_nodup s)

theorem turn_here (s : Finset I) {p q : ℕ} (h : q ≤ p) : turn s p q here = up := by
  rw [turn, ite_eq_right (not_lt_of_ge h)]
  exact (wheel s).formPerm.symm_apply_eq.mpr (List.formPerm_apply_head _ _ _ (wheel_nodup s)).symm

theorem turn_up_ne (s : Finset I) (p q : ℕ) : turn s p q up ≠ up := by
  rcases lt_or_ge p q with h | h
  · rw [turn_up s h]
    simp
  · intro he
    cases (turn s p q).injective (he.trans (turn_here s h).symm)

variable [Fintype I]

/-- Starting at any actual port we eventually encounter every other port. -/
theorem turn_reaches {s : Finset I} (p q : ℕ) {u v : Port I}
    (hu : u ∈ wheel s) (hv : v ∈ wheel s) :
    ∃ n : ℕ, ((turn s p q) ^ n) u = v :=
  ((turn_cycle s p q).2 hu hv).exists_nat_pow_eq

/-- Parent labels, increasing rank, and a proper three-coloring. -/
structure Tree (I X : Type) where
  g : I → X ≃ X
  a : X → I
  r : X → ℕ
  hr : ∀ x, r x < r (parent g a x)
  c : X → ℕ
  hc : ∀ x, c x ≤ 2
  ne : ∀ x, c x ≠ c (parent g a x)

abbrev State (I X : Type) := X × Port I

namespace Tree

variable (T : Tree I X)

abbrev f := parent T.g T.a
abbrev slots := inputs T.g T.a

def good (z : State I X) : Prop := z.2 ∈ wheel (T.slots z.1)

def rev : Tree I X where
  g := T.g
  a := T.a
  r := T.r
  hr := T.hr
  c := fun x => 2 - T.c x
  hc := fun _ => Nat.sub_le _ _
  ne := fun x => by
    have := T.hc x
    have := T.hc (T.f x)
    have := T.ne x
    unfold f at *
    omega

omit [Fintype I] [LinearOrder I] in
theorem rev_rev : T.rev.rev = T := by
  have h : (fun x => 2 - (2 - T.c x)) = T.c := funext fun x =>
    Nat.sub_sub_self (T.hc x)
  unfold rev
  simp only [h]

def spin (x : X) := turn (T.slots x) (T.c x) (T.c (T.f x))

theorem spin_rev (x : X) : T.rev.spin x = (T.spin x).symm := by
  change turn (T.slots x) (2 - T.c x) (2 - T.c (T.f x)) = _
  have h1 := T.hc x
  have h2 := T.hc (T.f x)
  have h3 : T.c x ≠ T.c (T.f x) := T.ne x
  unfold spin turn
  split_ifs <;> first | rfl | omega

theorem spin_good (x : X) {u : Port I} (h : T.good (x,u)) :
    T.good (x,T.spin x u) := (turn_cycle _ _ _).1.mapsTo h

/-- Cross an edge to the port at the opposite end. The extra place
representing the vertex is fixed. -/
def jump (z : State I X) : State I X :=
  match z.2 with
  | up => (T.f z.1,child (T.a z.1))
  | here => z
  | child i => ((T.g i).symm z.1,up)

def step (z : State I X) : State I X := T.jump (z.1,T.spin z.1 z.2)

theorem jump_good {z : State I X} (hz : T.good z) : T.good (T.jump z) := by
  obtain ⟨x,(_|_|i)⟩ := z
  · change child (T.a x) ∈ wheel (T.slots (T.f x))
    simp [slots, f, parent, mem_inputs]
  · exact hz
  · exact up_mem _

theorem jump_jump {z : State I X} (hz : T.good z) : T.jump (T.jump z) = z := by
  obtain ⟨x,(_|_|i)⟩ := z
  · simp [jump, f, parent]
  · rfl
  · have hi : i ∈ T.slots x := (child_mem _ _).mp hz
    simp only [jump, f, parent_of_input hi, mem_inputs.mp hi]

theorem step_good {z : State I X} (hz : T.good z) : T.good (T.step z) :=
  T.jump_good (T.spin_good z.1 hz)

theorem step_reverse {z : State I X} (hz : T.good z) :
    T.rev.step (T.jump (T.step z)) = T.jump z := by
  unfold step
  rw [T.jump_jump (T.spin_good z.1 hz)]
  simp only [spin_rev, Equiv.symm_apply_apply]
  rfl

end Tree
end Paper7.Auto

