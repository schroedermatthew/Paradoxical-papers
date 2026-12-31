import Paper7.AutoReturn

/-!
# Paper 7, §9.1. Every orbit of the first-return map is infinite

Once a traversal enters a child, it comes back from that child by induction
on the rank. Every forward-invariant set containing an incident port therefore
contains an ascent to the parent. This excludes all periodic traversals.
-/

noncomputable section

namespace Paper7.Auto.Tree
open Port Pairing

variable {I X : Type} [Fintype I] [LinearOrder I] (T : Tree I X)

theorem rotate_all {x : X} {P : Port I → Prop}
    (hP : ∀ u, T.good (x,u) → P u → P (T.spin x u))
    {u v : Port I} (hu : T.good (x,u)) (hv : T.good (x,v)) (h : P u) : P v := by
  obtain ⟨n,he⟩ := turn_reaches (T.c x) (T.c (T.f x)) hu hv
  have hpow : ∀ k : ℕ, T.good (x, (T.spin x ^ k) u) ∧ P ((T.spin x ^ k) u) := by
    intro k
    induction k with
    | zero => exact ⟨hu,h⟩
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ⟨T.spin_good _ ih.1, hP _ ih.1 ih.2⟩
  change (T.spin x ^ n) u = v at he
  rw [← he]
  exact (hpow n).2

variable (P : State I X → Prop) (closed : ∀ z, P z → P (T.step z))

include closed in
theorem rotate_child (x : X)
    (returns : ∀ y, T.r y < T.r x → P (y,up) → P (T.f y,child (T.a y)))
    (u : Port I) (hu : T.good (x,u)) (h : P (x,u)) (hne : T.spin x u ≠ up) :
    P (x,T.spin x u) := by
  have hgo := closed _ h
  change P (T.jump (x,T.spin x u)) at hgo
  have hspin : T.spin x u ∈ wheel (T.slots x) := T.spin_good _ hu
  cases e : T.spin x u with
  | up => exact (hne e).elim
  | here => rw [e] at hgo; exact hgo
  | child i =>
    rw [e, child_mem] at hspin
    rw [e] at hgo
    have hy : T.f ((T.g i).symm x) = x := parent_of_input hspin
    have hr : T.r ((T.g i).symm x) < T.r x := by
      have h' : T.r ((T.g i).symm x) < T.r (T.f ((T.g i).symm x)) := T.hr _
      rwa [hy] at h'
    have hh := returns _ hr hgo
    rwa [hy, mem_inputs.mp hspin] at hh

include closed in
/-- Every visit forces a later crossing to the parent. -/
theorem climb (x : X) (u : Port I) (hu : T.good (x,u)) (h : P (x,u)) :
    P (T.f x,child (T.a x)) := by
  induction x using WellFounded.induction (measure T.r).wf generalizing u with
  | h x ih =>
    by_contra hn
    have hs : ∀ v, P (x,v) → T.spin x v ≠ up := by
      intro v hv he
      have h' : P (T.jump (x,T.spin x v)) := closed _ hv
      rw [he] at h'
      exact hn h'
    have localStep : ∀ v, T.good (x,v) → P (x,v) → P (x,T.spin x v) := by
      intro v hv hh
      exact T.rotate_child P closed x (fun y hy h => ih y hy up (up_mem _) h)
        v hv hh (hs v hh)
    let w := (T.spin x).symm up
    have hw : T.good (x,w) := by
      unfold w
      rw [← T.spin_rev]
      exact T.rev.spin_good x (up_mem _)
    have h' : P (x,w) := T.rotate_all (P := fun i => P (x,i)) localStep hu hw h
    exact hs w h' ((T.spin x).apply_symm_apply up)

include closed in
/-- Entry from above forces visits to every place in the local order. -/
theorem from_up (x : X) (h : P (x,up)) (u : Port I) (hu : T.good (x,u)) :
    P (x,u) := by
  refine T.rotate_all (P := fun v => P (x,v)) ?_ (up_mem _) hu h
  intro v hv hh
  by_cases he : T.spin x v = up
  · rw [he]; exact h
  exact T.rotate_child P closed x (fun y _ h => T.climb P closed y up (up_mem _) h)
    v hv hh he

theorem step_unbounded (x : X) (k : ℕ) :
    ∃ n : ℕ, k ≤ T.r (T.step^[n] (x,here)).1 := by
  let Q : State I X → Prop := fun z => ∃ n : ℕ, T.step^[n] (x,here) = z
  have hQ : ∀ z, Q z → Q (T.step z) := by
    rintro z ⟨n,he⟩
    exact ⟨n+1,by rw [Function.iterate_succ_apply', he]⟩
  have hg : ∀ n : ℕ, T.good (T.step^[n] (x,here)) := by
    intro n
    induction n with
    | zero => exact here_mem _
    | succ n ih => rw [Function.iterate_succ_apply']; exact T.step_good ih
  induction k with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨n,hn⟩ := ih
    let z := T.step^[n] (x,here)
    obtain ⟨m,hm⟩ := T.climb Q hQ z.1 z.2 (hg n) ⟨n,rfl⟩
    exact ⟨m,by rw [hm]; exact Nat.succ_le_of_lt (lt_of_le_of_lt hn (T.hr _))⟩

theorem step_not_periodic (x : X) {n : ℕ} (hn : 0 < n) :
    T.step^[n] (x,here) ≠ (x,here) := by
  intro hp
  have h : Function.IsPeriodicPt T.step n (x,here) := hp
  obtain ⟨b,hb⟩ := Finite.bddAbove_range (fun i : Fin n => T.r (T.step^[i.val] (x,here)).1)
  obtain ⟨k,hk⟩ := T.step_unbounded x (b+1)
  rw [← h.iterate_mod_apply k] at hk
  exact Nat.not_succ_le_self b (le_trans hk (hb ⟨⟨k%n,Nat.mod_lt k hn⟩,rfl⟩))

theorem next_iterate (x : X) (n : ℕ) :
    ∃ m : ℕ, n ≤ m ∧ T.step^[m] (x,here) = (T.next^[n] x,here) := by
  induction n with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    obtain ⟨k,hk,h⟩ := ih
    obtain ⟨j,hj,e⟩ := (T.next_segment (T.next^[n] x)).positive
    exact ⟨j+k,by omega,by rw [Function.iterate_add_apply, h, e, Function.iterate_succ_apply']⟩

/-- There are no periodic points of the partner-successor automorphism. -/
theorem next_not_periodic (x : X) {n : ℕ} (hn : 0 < n) : T.next^[n] x ≠ x := by
  intro h
  obtain ⟨m,hm,e⟩ := T.next_iterate x n
  rw [h] at e
  exact T.step_not_periodic x (lt_of_lt_of_le hn hm) e

theorem iterate_injective (x : X) : Function.Injective (fun n : ℕ => T.next^[n] x) := by
  have hlt : ∀ m n : ℕ, m < n → T.next^[m] x ≠ T.next^[n] x := by
    intro m n h e
    apply T.next_not_periodic (T.next^[m] x) (Nat.sub_pos_of_lt h)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le, e]
  intro m n h
  exact le_antisymm (le_of_not_gt (fun h' => hlt _ _ h' h.symm))
    (le_of_not_gt (fun h' => hlt _ _ h' h))

theorem infinite_orbit (x : X) : (Set.range (fun n : ℕ => T.next^[n] x)).Infinite :=
  Set.infinite_range_of_injective (T.iterate_injective x)

end Paper7.Auto.Tree

