import Paper2.RootedHalf

/-! Appendix A.3. Simultaneous views. One pass through each exterior
branch supplies the central half seen by all the other games. A position
at depth n+1 needs only the first n+1 moves in its own exterior branch. -/

noncomputable section
open Classical

namespace Paper2.Rooted
open Marks EdgeGame

variable {C S K J : Type} {d : ℕ} {D : Rules C S d}
namespace Rules.Kinds

/-- The games putting the same star at the center. The Boolean r names
the center's side. -/
structure Star (E : D.Kinds K) (r : Bool) (e : J → K) where
  s : S
  incident : ∀ j, s ∈ E.endSet (e j) r
  distinct : Function.Injective (E.tag ∘ e)
  covers : ∀ i, D.has s i → ∃ j, E.tag (e j) = i

variable {E : D.Kinds K} {r : Bool} {e : J → K}
namespace Star
variable [Finite C] [Finite S] (A : E.Star r e) (h : D.Extendible)

def joint (u : Play (J → ℕ)) (w : List C) : S × Bool :=
  if q : ∃ j, w.getLast? = some (E.tag (e j)) then
    E.half h (e q.choose) (!r) (branch u q.choose) w.dropLast
  else (A.s,false)

theorem joint_nil (u : Play (J → ℕ)) : A.joint h u [] = (A.s,false) := by
  simp [joint]

theorem joint_edge (u : Play (J → ℕ)) (v : List C) (j : J) :
    A.joint h u (v ++ [E.tag (e j)]) = E.half h (e j) (!r) (branch u j) v := by
  have q : ∃ k, (v ++ [E.tag (e j)]).getLast? = some (E.tag (e k)) := ⟨j,by simp⟩
  have he : q.choose = j := A.distinct (by
    simpa [Function.comp_def,eq_comm] using q.choose_spec)
  rw [joint,dite_eq_left q,he]
  simp

theorem joint_prefix (u v : Play (J → ℕ)) (w : List C)
    (hs : ∀ n < w.length, u n = v n) : A.joint h u w = A.joint h v w := by
  unfold joint
  split
  next q =>
    apply half_prefix
    intro n hn
    have hnz : w ≠ [] := by
      rintro rfl
      simp at q
    have hl := List.length_pos_iff.mpr hnz
    rw [List.length_dropLast] at hn
    unfold branch
    rw [hs n (by omega)]
  · rfl

/-- Pad an available history arbitrarily. At this round the padding
is beyond the part of any branch used in joint. -/
def pad (n : ℕ) (t : Fin n → J → ℕ) : Play (J → ℕ) :=
  fun l => if hl : l < n then t ⟨l,hl⟩ else 0

def view : View J ℕ :=
  fun j n t => (E.realize_proposals (e j) (fun z => A.joint h (pad n t) (z.take n))).choose n

theorem entry_view (j : J) (u : Play (J → ℕ)) (w : List C) :
    E.entry (e j) r (center (A.view h) u j) w = A.joint h u w := by
  let n := w.length
  let t := before u n
  have hw : (w ++ E.anchor (e j) r).length = n ∨ (w ++ E.anchor (e j) r).length = n+1 := by
    cases r <;> simp [anchor,n]
  have eq := (E.realize_proposals (e j) (fun z => A.joint h (pad n t) (z.take n))).choose_spec
    n (w ++ E.anchor (e j) r) hw
  have ht : (w ++ E.anchor (e j) r).take n = w := by simp [n]
  rw [ht] at eq
  exact eq.trans (A.joint_prefix h _ _ w (fun l hl => by
    rw [pad,dite_eq_left hl]
    rfl))

def run (j : J) (u : Play (J → ℕ)) : Run :=
  if r then (branch u j,center (A.view h) u j) else (center (A.view h) u j,branch u j)

def tree (j : J) (u : Play (J → ℕ)) :=
  E.origin h (e j) r (A.run h j u)

theorem center_stream (j : J) (u : Play (J → ℕ)) :
    stream r (A.run h j u) = center (A.view h) u j := by cases r <;> rfl

theorem outer_stream (j : J) (u : Play (J → ℕ)) :
    stream (!r) (A.run h j u) = branch u j := by cases r <;> rfl

theorem half_at (j : J) (u : Play (J → ℕ)) (w : List C)
    (hne : w.getLast? ≠ some (E.tag (e j))) (hp : Path D.turn (A.tree h j u) w) :
    (A.tree h j u).val w = E.half h (e j) r (center (A.view h) u j) w := by
  rw [tree,E.half_eval h _ _ _ _ hne hp,A.center_stream]

theorem tree_root (j : J) (u : Play (J → ℕ)) :
    (A.tree h j u).val [] = (A.s,false) := by
  rw [A.half_at h j u [] (by simp) ⟨trivial,by simp⟩,half]
  simp only [A.entry_view,A.joint_nil,accept_legal _ (A.incident j)]

theorem root_star (j : J) (u : Play (J → ℕ)) : D.star (A.tree h j u) = A.s :=
  congrArg Prod.fst (A.tree_root h j u)

/-- The proposed child in every active direction is compatible with its
parent. At depth one use independence of the two endpoint choices. -/
theorem joint_fit (j : J) (u : Play (J → ℕ)) (w : List C) (i : C)
    (hl : Live D.turn (A.tree h j u) w) (hi : D.has (A.joint h u w).1 i) :
    D.Fits (A.joint h u w).1 i (A.joint h u (i::w)).1 := by
  cases w using List.reverseRecOn with
  | nil =>
    rw [A.joint_nil] at hi ⊢
    obtain ⟨k,rfl⟩ := A.covers i hi
    have he := A.joint_edge h u [] k
    rw [List.nil_append] at he
    rw [he]
    exact E.fit_ends (A.incident k) (E.half_root _ _ _ _)
  | append_singleton v c =>
    have hact := (D.turn_ne_iff _ _).mp ((live_append _ _ _).mp hl).2.2
    change D.has (D.star (A.tree h j u)) c at hact
    rw [A.root_star] at hact
    obtain ⟨k,rfl⟩ := A.covers c hact
    rw [A.joint_edge] at hi
    rw [A.joint_edge,← List.cons_append,A.joint_edge]
    exact E.half_step h _ _ _ _ _ hi

theorem own_half (j : J) (u : Play (J → ℕ)) (w : List C)
    (hne : w.getLast? ≠ some (E.tag (e j))) (hp : Path D.turn (A.tree h j u) w) :
    (A.tree h j u).val w = A.joint h u w := by
  induction w with
  | nil => rw [A.tree_root,A.joint_nil]
  | cons i w ih =>
    have hn : w.getLast? ≠ some (E.tag (e j)) := by
      cases w with
      | nil => simp
      | cons a w => exact hne
    have hp' : Path D.turn (A.tree h j u) w := ⟨hp.1.1,hp.2.tail⟩
    have eq := ih hn hp'
    have hi : D.has (A.joint h u w).1 i := by
      rw [← eq]
      exact (D.fits_at hp.1).1
    rw [A.half_at h j u w hn hp'] at eq
    rw [A.half_at h j u _ hne hp,half]
    simp only [A.entry_view,eq,D.child_legal h (A.joint_fit h j u w i hp'.1 hi)]

theorem tree_at (j : J) (u : Play (J → ℕ)) (w : List C)
    (hp : Path D.turn (A.tree h j u) w) : (A.tree h j u).val w = A.joint h u w := by
  by_cases hne : w.getLast? = some (E.tag (e j))
  · obtain ⟨v,rfl⟩ : ∃ v, v ++ [E.tag (e j)] = w :=
      ⟨w.dropLast,List.dropLast_append_getLast? _ hne⟩
    have hn : v.getLast? ≠ some (E.tag (e j)) :=
      fun hv => (List.isChain_append.mp hp.2).2.2 _ hv _ rfl rfl
    have hv : Path D.turn (D.turn (E.tag (e j)) (A.tree h j u)) v :=
      ⟨((live_append _ _ _).mp hp.1).1,(List.isChain_append.mp hp.2).1⟩
    rw [A.joint_edge,← D.turn_eval,tree,E.other]
    rw [tree,E.other] at hv
    rw [E.half_eval h _ _ _ _ hn hv,A.outer_stream]
  · exact A.own_half h j u w hne hp

/-- The central descriptions in all games agree for every family of
exterior moves, before any determinacy or strategy assumptions. -/
theorem common (u : Play (J → ℕ)) (i j : J) :
    A.tree h i u = A.tree h j u :=
  same_tree _ _ fun w hi hj => (A.tree_at h i u w hi).trans (A.tree_at h j u w hj).symm

end Star
end Rules.Kinds
end Paper2.Rooted
