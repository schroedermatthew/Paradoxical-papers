import Paper2.Motion
import Paper2.RootedLevels

/-! §6.2. Pair the live slots of each kind and lift to a product of
finite permutation groups. An active step changes both coordinates. -/

noncomputable section
open Classical
namespace Paper2.Rooted
open Marks

variable {S K I P : Type} {d n : ℕ} {M : Menu S K I d}

structure Scheme (M : Menu S K I d) (P : Type) where
  label : P → S
  perm : M.tags → P → P
  invol : ∀ k, Function.Involutive (perm k)
  off : ∀ k p, ¬M.rules.has (label p) k → perm k p = p
  on : ∀ k p, M.rules.has (label p) k →
    M.rules.has (label (perm k p)) k ∧ M.side (label (perm k p)) ≠ M.side (label p)

namespace Scheme
variable (A : Scheme M P) (g : M.tags ↪ Fin n) (F : Motion n)

def act (k : M.tags) (x : P × F.X) : P × F.X :=
  if M.rules.has (A.label x.1) k then (A.perm k x.1,F.ρ (g k) x.2) else x

theorem inv (k : M.tags) : Function.Involutive (A.act g F k) := by
  intro x
  by_cases h : M.rules.has (A.label x.1) k
  · simp only [act,ite_eq_left h,ite_eq_left (A.on k _ h).1,A.invol k _,F.invol _ _]
  · simp only [act,ite_eq_right h]

theorem good (k : M.tags) (x : P × F.X) (h : M.rules.has (A.label x.1) k) :
    M.rules.has (A.label (A.act g F k x).1) k ∧
      M.rules.side (A.label (A.act g F k x).1) ≠ M.rules.side (A.label x.1) ∧
      M.rules.allowed (A.label x.1) k (A.label (A.act g F k x).1) := by
  rw [act,ite_eq_left h]
  exact ⟨(A.on k _ h).1,(A.on k _ h).2,trivial⟩

def tree (x : P × F.X) := M.rules.fromAction (A.act g F) (A.label ∘ Prod.fst)
  (fun _ => false) (A.inv g F) (fun _ _ h => ite_eq_right h) (A.good g F) x

theorem tree_step (k : M.tags) (x : P × F.X) :
    A.tree g F (A.act g F k x) = M.rules.turn k (A.tree g F x) := by
  apply Subtype.ext
  funext w
  change (A.label (walk (A.act g F) w (A.act g F k x)).1,false) =
    (A.label (walk (A.act g F) (w ++ [k]) x).1,false)
  rw [walk_append]
  rfl

theorem degree [Finite S] (x : P × F.X) :
    (near (A.act g F) 1 x).Finite ∧ (near (A.act g F) 1 x).ncard ≤ d := by
  let U := {k | M.rules.has (A.label x.1) k}
  have h : near (A.act g F) 1 x ⊆ (fun k => A.act g F k x) '' U := by
    rintro _ ⟨hne,w,hw,rfl⟩
    cases w with
    | nil => exact (hne rfl).elim
    | cons k w =>
      have he : w = [] := by simpa using hw
      subst w
      exact ⟨k,by_contra (fun h => hne (show A.act g F k x = x from ite_eq_right h)),rfl⟩
  exact ⟨(Set.toFinite _).subset h,(Set.ncard_le_ncard h).trans
    ((Set.ncard_image_le (Set.toFinite U)).trans (M.rules.bound _))⟩

theorem follow (x : P × F.X) (w : List M.tags) (h : Live M.rules.turn (A.tree g F x) w) :
    (walk (A.act g F) w x).2 = walk (fun j => F.ρ j) (w.map g) x.2 := by
  induction w with
  | nil => rfl
  | cons k w ih =>
    have hk := (M.rules.turn_ne_iff _ _).mp h.2
    rw [← map_walk (A.tree_step g F)] at hk
    change M.rules.has (A.label (walk (A.act g F) w x).1) k at hk
    change (A.act g F k (walk (A.act g F) w x)).2 = _
    rw [act,ite_eq_left hk]
    exact congrArg (F.ρ _) (ih h.1)

theorem free (x : P × F.X) (w : List M.tags) (hn : w ≠ []) (hc : w.IsChain (· ≠ ·))
    (h : Live M.rules.turn (A.tree g F x) w) : walk (A.act g F) w x ≠ x := by
  intro he
  have hw : (w.map g).IsChain (· ≠ ·) :=
    (List.isChain_map _).mpr (hc.imp fun _ _ h' e => h' (g.injective e))
  exact F.free _ (by simpa using hn) hw x.2
    ((A.follow g F x w h).symm.trans (congrArg Prod.snd he))

def mark (z : Marked (A.act g F) d) : M.rules.Full :=
  ⟨(A.tree g F z.val.1,z.val.2),by
    refine ⟨?_,?_,?_⟩
    · intro w k u h
      rw [← map_walk (A.tree_step g F)] at h
      apply z.property.1
      rw [walk_append,walk_append]
      exact congrArg (walk (A.act g F) u)
        (show A.act g F k (walk (A.act g F) w z.val.1) = _ from ite_eq_right h)
    · intro w k u
      apply z.property.1
      rw [walk_append,walk_append]
      exact congrArg (walk (A.act g F) u) (A.inv g F k _)
    · intro w v j hn hj hc hl
      rw [← map_walk (A.tree_step g F)] at hl
      apply Ne.symm
      apply z.property.2
      refine ⟨?_,v,hj,(walk_append _ v w _).symm⟩
      rw [walk_append]
      exact A.free g F _ _ hn hc hl⟩

theorem reroot_mark (k : M.tags) (z : Marked (A.act g F) d) :
    A.mark g F (reroot k z) = M.rules.move k (A.mark g F z) :=
  Subtype.ext (Prod.ext (A.tree_step g F k _) rfl)

def swap (i : I) (p : P) : P :=
  if h : M.seen (A.label p) i then A.perm h.choose p else p

theorem swap_eq (i : I) (p : P) (k : M.tags) (hk : M.rules.has (A.label p) k)
    (he : M.color k.val = i) : A.swap i p = A.perm k p := by
  have h : M.seen (A.label p) i := ⟨k,hk,he⟩
  rw [swap,dite_eq_left h,M.unique h.choose_spec.1 hk (h.choose_spec.2.trans he.symm)]

theorem swap_inv (i : I) : Function.Involutive (A.swap i) := by
  intro p
  by_cases h : M.seen (A.label p) i
  · obtain ⟨k,hk,he⟩ := h
    rw [A.swap_eq i p k hk he,A.swap_eq i _ k (A.on _ _ hk).1 he,A.invol k _]
  · simp only [swap,dite_eq_right h]

end Scheme
end Paper2.Rooted
