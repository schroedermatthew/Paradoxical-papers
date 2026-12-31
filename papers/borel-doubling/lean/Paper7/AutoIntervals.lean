import Paper7.AutoOrder

/-!
# Paper 7, §9.1. Each finite past occurs as an interval

The only possible entrance from outside a past is its root's parent port.
Entry at that port reaches every vertex in the past. Leaving and returning
would therefore give a periodic traversal, excluded by increasing rank.
-/

noncomputable section
namespace Paper7.Auto.Tree
open Port Pairing

variable {I X : Type} [Fintype I] [LinearOrder I] (T : Tree I X)

abbrev subtree := past T.g T.a

/-- The set seen after entering a past is forward invariant. -/
def seen (v : X) (z : State I X) : Prop := Along T.step (v,up) z

theorem seen_closed (v : X) (z : State I X) (hz : T.seen v z) :
    T.seen v (T.step z) := hz.trans ⟨1,rfl⟩

/-- Once the parent is reached from above, the parent's cyclic order
visits the port that crosses to this particular child. -/
theorem seen_child {v y : X} (h : T.seen v (T.f y,up)) : T.seen v (y,up) := by
  let j := child (T.a y)
  let p := (T.spin (T.f y)).symm j
  have hj : T.good (T.f y,j) := T.jump_good (z := (y,up)) (up_mem _)
  have hp : T.good (T.f y,p) := by
    unfold p
    rw [← T.spin_rev]
    exact T.rev.spin_good _ hj
  have hz := T.from_up _ (T.seen_closed v) _ h p hp
  have hstep : T.step (T.f y,p) = (y,up) := by
    change T.jump (T.f y,T.spin (T.f y) ((T.spin (T.f y)).symm j)) = _
    rw [Equiv.apply_symm_apply]
    exact T.jump_jump (z := (y,up)) (up_mem _)
  exact hstep ▸ T.seen_closed _ _ hz

theorem past_entered {v x : X} (hx : x ∈ T.subtree v) : T.seen v (x,up) := by
  obtain ⟨n,hn⟩ := hx
  change T.f^[n] x = v at hn
  induction n generalizing x with
  | zero =>
    change x = v at hn
    subst x
    exact Along.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hn
    exact T.seen_child (ih hn)

theorem past_seen {v x : X} (hx : x ∈ T.subtree v) : T.seen v (x,here) :=
  T.from_up _ (T.seen_closed v) x (T.past_entered hx) here (here_mem _)

/-- Entry from outside a past crosses its unique top edge. -/
theorem entry_edge {v : X} {z : State I X} (hz : T.good z)
    (ho : z.1 ∉ T.subtree v) (hi : (T.step z).1 ∈ T.subtree v) :
    T.step z = (v,up) := by
  obtain ⟨x,u⟩ := z
  have h : T.spin x u ∈ wheel (T.slots x) := T.spin_good _ hz
  change T.jump (x,T.spin x u) = _
  change (T.jump (x,T.spin x u)).1 ∈ T.subtree v at hi
  cases he : T.spin x u with
  | here => rw [he] at hi; exact (ho hi).elim
  | up =>
    rw [he] at hi
    obtain ⟨n,hn⟩ := hi
    exact (ho ⟨n+1,by rw [Function.iterate_succ_apply]; exact hn⟩).elim
  | child i =>
    rw [he,child_mem] at h
    rw [he] at hi
    obtain ⟨n,hn⟩ := hi
    change T.f^[n] ((T.g i).symm x) = v at hn
    cases n with
    | zero => exact Prod.ext hn rfl
    | succ n =>
      rw [Function.iterate_succ_apply,show T.f ((T.g i).symm x) = x from parent_of_input h] at hn
      exact (ho ⟨n,hn⟩).elim

theorem enter_from_outside {v y z : X} (hy : y ∉ T.subtree v) (hz : z ∈ T.subtree v)
    (h : Along T.step (y,here) (z,here)) : Along T.step (y,here) (v,up) := by
  by_contra hno
  have away : ∀ n : ℕ, T.good (T.step^[n] (y,here)) ∧
      (T.step^[n] (y,here)).1 ∉ T.subtree v := by
    intro n
    induction n with
    | zero => exact ⟨here_mem _,hy⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨T.step_good ih.1,fun hi => hno ⟨n+1,?_⟩⟩
      rw [Function.iterate_succ_apply']
      exact T.entry_edge ih.1 ih.2 hi
  obtain ⟨n,hn⟩ := h
  have he := (away n).2
  rw [hn] at he
  exact he hz

theorem along_steps {x y : X} (h : Along T.next x y) : Along T.step (x,here) (y,here) := by
  obtain ⟨n,rfl⟩ := h
  obtain ⟨m,_,he⟩ := T.next_iterate x n
  exact ⟨m,he⟩

/-- Convexity of each past in the order determined by the successor. -/
theorem past_interval {v x y z : X} (hx : x ∈ T.subtree v) (hz : z ∈ T.subtree v)
    (hxy : Along T.next x y) (hyz : Along T.next y z) : y ∈ T.subtree v := by
  by_contra hy
  have h1 : Along T.step (v,up) (y,here) := (T.past_seen hx).trans (T.along_steps hxy)
  have h2 := T.enter_from_outside hy hz (T.along_steps hyz)
  obtain ⟨m,hm⟩ := h1
  obtain ⟨n,hn⟩ := h2
  have hpos : 0 < n := by
    cases n with
    | zero =>
      change (y,here) = (v,up) at hn
      cases hn
    | succ => omega
  apply T.step_not_periodic y (show 0 < m+n by omega)
  rw [Function.iterate_add_apply,hn,hm]

omit [Fintype I] [LinearOrder I] in
theorem nested (x : X) : T.subtree x ⊆ T.subtree (T.f x) := by
  rintro y ⟨n,hn⟩
  exact ⟨n+1,by rw [Function.iterate_succ_apply',hn]⟩

omit [Fintype I] [LinearOrder I] in
/-- Along the upward path, nested finite intervals exhaust the component. -/
theorem intervals_exhaust (x : X) :
    (⋃ n : ℕ, T.subtree (T.f^[n] x)) = {y | (Meet.graph T.f).Reachable x y} := by
  ext y
  rw [Set.mem_iUnion,Set.mem_ofPred_eq,← Meet.iff_reachable]
  exact ⟨fun ⟨n,m,h⟩ => ⟨n,m,h.symm⟩,fun ⟨n,m,h⟩ => ⟨n,m,h.symm⟩⟩


/-- Project a port onto the next vertex, including the present one when
already at a vertex position. -/
def projection (z : State I X) : X := if z.2 = here then z.1 else T.exitVertex z

theorem projection_step {z : State I X} (hz : T.good z) :
    T.projection (T.step z) = T.exitVertex z := by
  unfold projection
  split
  · rename_i h
    have e := (Segment.one (U := T) z).unique h (T.exit_segment hz) rfl
    have he := congrArg Prod.fst e
    exact he
  · rename_i h
    have e := (T.exit_segment hz).unique rfl (.more h (T.exit_segment (T.step_good hz))) rfl
    have he := congrArg Prod.fst e
    exact he.symm

theorem projection_along {z : State I X} (hz : T.good z) :
    Along T.next (T.projection z) (T.projection (T.step z)) := by
  rw [T.projection_step hz]
  obtain ⟨x,p⟩ := z
  cases p with
  | up => exact Along.refl _
  | child => exact Along.refl _
  | here => exact ⟨1,rfl⟩

theorem steps_along {x y : X} (h : Along T.step (x,here) (y,here)) :
    Along T.next x y := by
  obtain ⟨n,hn⟩ := h
  have path (m : ℕ) : T.good (T.step^[m] (x,here)) ∧
      Along T.next x (T.projection (T.step^[m] (x,here))) := by
    induction m with
    | zero => exact ⟨here_mem _,Along.refl _⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨T.step_good ih.1,ih.2.trans (T.projection_along ih.1)⟩
  have he := (path n).2
  rw [hn] at he
  exact he

/-- In the rising case the vertex precedes all its descendants. -/
theorem root_first {v x : X} (h : T.c v < T.c (T.f v)) (hx : x ∈ T.subtree v) :
    Along T.next v x := by
  have he : T.step (v,up) = (v,here) := by
    change T.jump (v,T.spin v up) = _
    rw [show T.spin v up = here from turn_up _ h]
    rfl
  obtain ⟨n,hn⟩ := T.past_seen hx
  cases n with
  | zero =>
    change (v,up) = (x,here) at hn
    cases hn
  | succ n =>
    rw [Function.iterate_succ_apply,he] at hn
    exact T.steps_along ⟨n,hn⟩

/-- In the falling case it follows all of them. -/
theorem root_last {v x : X} (h : T.c (T.f v) < T.c v) (hx : x ∈ T.subtree v) :
    Along T.next x v := by
  have he : T.rev.c v < T.rev.c (T.rev.f v) := by
    change 2 - T.c v < 2 - T.c (T.f v)
    have := T.hc v
    omega
  obtain ⟨n,hn⟩ := T.rev.root_first he hx
  have hleft : Function.LeftInverse T.next T.rev.next := T.automorphism.right_inv
  exact ⟨n,by rw [← hn]; exact hleft.iterate n v⟩

end Paper7.Auto.Tree

