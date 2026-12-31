import Paper7.RecurrentTile
import Paper7.RecurrentRay

/-! # Paper 7 §6.3. Growing a guarded tree from a tile

Keep moving in the same tile until crossing a boundary edge.
The new tile has bound at most the level of that edge. At an internal
edge both endpoints belong to the same tile, whichever endpoint was
reached first.
-/

noncomputable section
open Function Set Classical
namespace Paper7.Recurrent.Place
variable {n : ℕ}

structure Match (p : Place n) (a : Slot) (q : Place n) : Prop where
  send : p.sends a ↔ q.gets (rev a)
  receive : p.gets a ↔ q.sends (rev a)
  within : p.inside a → q.tile = p.tile ∧ q.v = p.v * edge a
  other : q.inside (rev a) → p.tile = q.tile ∧ p.v = q.v * edge (rev a)

theorem Match.reverse {p q : Place n} {a : Slot} (h : Match p a q) :
    Match q (rev a) p := by
  constructor
  · rw [rev_invol]
    exact h.receive.symm
  · rw [rev_invol]
    exact h.send.symm
  · exact h.other
  · rw [rev_invol]
    exact h.within

theorem select (hn : 2 ≤ n) (p : Place n) (a : Slot) :
    ∃ q : Place n, Match p a q ∧ q.tile.bound ≤ max p.tile.bound (level n a) := by
  by_cases h : p.inside a
  · let q : Place n := ⟨p.tile,p.v * edge a,h⟩
    have back : q.v * edge (rev a) = p.v := by simp [q,edge_rev]
    have e := p.tile.legal.linked p.v p.mem a h
    have d := q.tile.legal.linked q.v q.mem (rev a)
      (by rw [back]; exact p.mem)
    rw [back,rev_level] at d
    refine ⟨q,⟨?_,?_,fun _ => ⟨rfl,rfl⟩,fun _ => ⟨rfl,back.symm⟩⟩,le_max_left _ _⟩
    · rw [gets,rev_level,rev_invol]
      exact e
    · rw [sends,rev_level]
      exact d.symm
  · obtain ⟨q,blank,eq,ho,hi⟩ := fresh hn (rev a) (p.gets a) (p.sends a)
      (fun get send => p.no_both _ send get)
    refine ⟨q,⟨hi.symm,ho.symm,fun k => (h k).elim,fun k => (blank k).elim⟩,?_⟩
    rw [eq,rev_level]
    exact le_max_right _ _

/-- Development on reduced words. The bit level at which freedom
starts can be bounded using the levels seen along a single path. -/
theorem grow_from (hn : 2 ≤ n) (p : Place n) :
    ∃ w : Γ → Place n, w 1 = p ∧ (∀ v a, Match (w v) a (w (v * edge a))) ∧
      ∀ v j, p.tile.bound ≤ j → (∀ b ∈ v.toWord, level n b ≤ j) → (w v).tile.bound ≤ j := by
  choose f hf hb using select hn
  let w (v : Γ) := v.toWord.foldl f p
  have append (u : Word) (a : Slot) :
      Match (u.foldl f p) a ((u ++ [a]).foldl f p) := by
    rw [List.foldl_append]
    exact hf _ _
  refine ⟨w,by simp [w],?_,?_⟩
  · intro v a
    unfold w
    rw [reduced_step]
    split
    · rename_i h
      have back := (append v.toWord.dropLast (rev a)).reverse
      rwa [List.dropLast_append_getLast? _ h,rev_invol a] at back
    · exact append _ _
  · intro v j hp h
    unfold w
    clear w append
    generalize v.toWord = u at h ⊢
    induction u generalizing p with
    | nil => exact hp
    | cons a u ih =>
      rw [List.foldl_cons]
      exact ih _ ((hb _ a).trans (max_le hp (h _ (by simp))))
        (fun b e => h b (List.mem_cons_of_mem a e))

theorem Match.link {p q : Place n} {a : Slot} (h : Match p a q) (i : ℕ) :
    a ∈ (p.star i).out ↔ a ∈ (q.star i).inc := by
  by_cases e : level n a = i
  · have d := h.send
    rwa [sends,gets,rev_invol,rev_level,e] at d
  · exact iff_of_false
      (fun t => e (level_eq ((p.tile.legal.valid _ p.mem i).1 t)))
      (fun t => e (level_eq ((q.tile.legal.valid _ q.mem i).2 t)))

end Paper7.Recurrent.Place