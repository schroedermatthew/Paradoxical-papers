import Paper7.BarrierLoopPairs

/-! # Paper 7 §4.3. Loop replacement with displacement at most two

Once the tails still bearing loops form an independent set A, any
exchange of such a loop with a spare slot of a neighbor changes that
neighbor's target to a vertex just one step away. Consequently all
arrows from outside A remain of length at most one, even if a neighbor
helps repeatedly. The two passes avoid the auxiliary star partition.
-/

noncomputable section

open Classical Function Set Paper7.Threshold Paper7.Ordering

namespace Paper7.Arrows

variable {n : ℕ} {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {u : Rule X n}

namespace Loops

structure Safe (u : Rule X n) (A : X → Prop) (v : Rule X n) : Prop where
  near : ∀ x i, ∃ z, Hop u x z ∧ Hop u z (target v x i)
  off : ∀ x i, ¬ A x → Hop u x (target v x i)
  loops : ∀ x i, target v x i = x → A x

variable (p : Painting u)

/-- Process all loops in slot i with a nontrivial neighbor in color d.
That neighbor cannot itself be a source of this exchange. -/
theorem clear {A : X → Prop} (sep : Separated p A) (v : Rule X n)
    (safe : Safe u A v) (d : Palette n) (i : Fin (n+1)) :
    ∃ w : Rule X n, Safe u A w ∧ Drops v w ∧
      ∀ x, p.flip d x ≠ x → target w x i ≠ x := by
  let f := p.flip d
  have mf : Measurable f := p.measurable_flip d
  have inv : Involutive f := p.involution d
  let P (x : X) := f x ≠ x ∧ target v x i = x
  have mp : MeasurableSet {x | P x} :=
    (measurableSet_eq_fun mf measurable_id).compl.inter
      (measurableSet_eq_fun (measurable_target v i) measurable_id)
  have selected (x) (h : P x) : A x := safe.loops _ _ h.2
  have apart (x) (h : P x) : ¬ A (f x) := sep x d (selected x h) h.1
  obtain ⟨j,mj,good⟩ := finite_choice (fun x k => target v (f x) k ≠ x)
    (fun k => (measurableSet_eq_fun ((measurable_target v k).comp mf) measurable_id).compl)
    (fun x => spare v (f x) x)
  have hj : Measurable j := measurable_switch mj (fun k _ => k) (fun _ => measurable_const)
  obtain ⟨w,swap,cases⟩ := redirect f P i j v inv
    (fun x h a => (apart x h (selected _ a)).elim) mf mp hj
  have changes (x k) : target w x k = target v x k ∨
      (target w x k ≠ x ∧ (Hop u x (target w x k) ∨
        (A x ∧ Hop u (f x) (target w x k)))) := by
    rcases cases x k with e|⟨h,_,e⟩|⟨h,_,e⟩
    · exact .inl e
    · rw [e]
      exact .inr ⟨good x,.inr ⟨selected x h,safe.off _ _ (apart x h)⟩⟩
    · rw [e,h.2]
      exact .inr ⟨fun e => h.1 (congrArg f e),.inl (p.hop d x)⟩
  have drops : Drops v w := by
    intro x k eq
    rcases changes x k with e|⟨ne,_⟩
    · exact e.symm.trans eq
    · exact (ne eq).elim
  refine ⟨w,⟨?_,?_,fun x k eq => safe.loops x k (drops x k eq)⟩,drops,?_⟩
  · intro x k
    rcases changes x k with e | ⟨_,h|⟨_,h⟩⟩
    · rw [e]
      exact safe.near x k
    · exact ⟨x,.inl rfl,h⟩
    · exact ⟨f x,p.hop d x,h⟩
  · intro x k a
    rcases changes x k with e | ⟨_,h|⟨h,_⟩⟩
    · rw [e]
      exact safe.off x k a
    · exact h
    · exact (a h).elim
  · intro x ne eq
    exact good x ((swap x ⟨ne,drops x i eq⟩).symm.trans eq)

/-- The second pass removes each remaining loop. All the tests already
passed continue to hold since an exchange never creates a loop. -/
theorem finish {A : X → Prop} (sep : Separated p A) (v : Rule X n)
    (safe : Safe u A v) (s : Finset (Palette n × Fin (n+1))) :
    ∃ w : Rule X n, Safe u A w ∧
      ∀ t ∈ s, ∀ x, p.flip t.1 x ≠ x → target w x t.2 ≠ x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨v,safe,by simp⟩
  | @insert t s _ ih =>
    obtain ⟨w,hw,old⟩ := ih
    obtain ⟨z,hz,drop,add⟩ := clear p sep w hw t.1 t.2
    refine ⟨z,hz,?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl|h
    · exact add
    · intro x ne hx
      exact old b h x ne (drop _ _ hx)

end Loops

open Loops

/-- A Borel rule among the original tagged copies with the same counts,
without loops, and whose endpoints are at most two old steps apart. -/
theorem eliminate_loops (u : Rule X n) :
    ∃ v : Rule X n, (∀ a, a.1 ≠ (v a).1) ∧
      ∀ a, ∃ z, Hop u a.1 z ∧ Hop u z (v a).1 := by
  obtain ⟨c,mc,proper⟩ := coloring u
  let p : Painting u := ⟨c,mc,proper⟩
  obtain ⟨v,hv,sep⟩ := separate p
  have safe : Safe u (HasLoop v) v :=
    ⟨fun x i => ⟨x,.inl rfl,hv x i⟩,fun x i _ => hv x i,fun _ i h => ⟨i,h⟩⟩
  obtain ⟨w,hw,done⟩ := finish p sep v safe Finset.univ
  have original (a : E X n) : target w (w a).1 (w a).2 = a.1 := by
    simp [target]
  refine ⟨w,?_,?_⟩
  · intro a e
    obtain ⟨d,ne⟩ := has_move p (w a).1
    exact done (d,(w a).2) (Finset.mem_univ _) _ ne ((original a).trans e)
  · intro a
    obtain ⟨z,h,h'⟩ := hw.near (w a).1 (w a).2
    rw [original] at h'
    exact ⟨z,h'.symm,h.symm⟩

end Paper7.Arrows
