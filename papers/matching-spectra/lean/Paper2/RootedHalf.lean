import Paper2.RootedPlay

/-! The two halves in an edge game can be decoded independently. Word
coordinates in this file are relative to the chosen endpoint. -/

noncomputable section
open Classical

namespace Paper2.Rooted
open Marks EdgeGame
variable {C S K : Type} {d : ℕ}

namespace Rules

variable {D : Rules C S d}

theorem Fits.swap {s t : S} {i : C} (h : D.Fits s i t) : D.Fits t i s :=
  ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.2,h.2.2.2.1⟩

theorem same_tree (x y : D.Tree)
    (h : ∀ w, Path D.turn x w → Path D.turn y w → x.val w = y.val w) : x = y := by
  apply D.eq_of_path_data
  intro w hw
  apply h w hw
  induction w with
  | nil => exact ⟨trivial,by simp⟩
  | cons i w ih =>
    have hx : Path D.turn x w := ⟨hw.1.1,hw.2.tail⟩
    have hy := ih hx
    have he := h w hx hy
    refine ⟨⟨hy.1,(D.turn_ne_iff _ _).mpr ?_⟩,hw.2⟩
    change D.has (D.star (walk D.turn w y)) i
    rw [D.star_at,← he]
    exact (D.fits_at hw.1).1

namespace Kinds
variable (E : D.Kinds K)

/-- False denotes the source endpoint and true the target. -/
def endSet (e : K) (r : Bool) := if r then E.tgt e else E.src e

theorem end_nonempty (e : K) (r : Bool) : (E.endSet e r).Nonempty := by
  cases r
  · exact E.src_exists e
  · exact E.tgt_exists e

theorem fit_ends {e : K} {r : Bool} {s t : S}
    (hs : s ∈ E.endSet e r) (ht : t ∈ E.endSet e (!r)) : D.Fits s (E.tag e) t := by
  cases r
  · exact E.compatible e _ _ hs ht
  · exact (E.compatible e _ _ ht hs).swap

def anchor (e : K) (r : Bool) : List C := if r then [E.tag e] else []

def stream (r : Bool) (p : Run) := if r then p.2 else p.1

variable [Finite C] [Finite S]

def entry (e : K) (r : Bool) (u : Play ℕ) (w : List C) : S × Bool :=
  E.proposal e (u w.length) (w ++ E.anchor e r)

def half (h : D.Extendible) (e : K) (r : Bool) (u : Play ℕ) : List C → S × Bool
  | [] =>
    let a := E.entry e r u []
    (accept _ (E.end_nonempty e r) a.1, a.2)
  | i::w =>
    let a := E.entry e r u (i::w)
    (D.child h i (half h e r u w).1 a.1, a.2)

theorem half_root (h : D.Extendible) (e : K) (r : Bool) (u : Play ℕ) :
    (E.half h e r u []).1 ∈ E.endSet e r := accept_mem _ _ _

theorem half_step (h : D.Extendible) (e : K) (r : Bool) (u : Play ℕ) (w : List C) (i : C)
    (hi : D.has (E.half h e r u w).1 i) :
    D.Fits (E.half h e r u w).1 i (E.half h e r u (i::w)).1 :=
  (D.child_spec h i _ _).resolve_right (fun hx => hx.1 hi)

theorem half_prefix (h : D.Extendible) (e : K) (r : Bool) (u v : Play ℕ) (w : List C)
    (hp : ∀ n ≤ w.length, u n = v n) :
    E.half h e r u w = E.half h e r v w := by
  induction w with
  | nil => simp only [half,entry,hp _ le_rfl]
  | cons i w ih =>
    have ht := ih (fun n hn => hp n (by simp; omega))
    simp only [half,ht,entry,hp _ le_rfl]

def origin (h : D.Extendible) (e : K) (r : Bool) (p : Run) :=
  walk D.turn (E.anchor e r) ((E.rounds h).tree e p)

theorem other (h : D.Extendible) (e : K) (r : Bool) (p : Run) :
    D.turn (E.tag e) (E.origin h e r p) = E.origin h e (!r) p := by
  cases r
  · rfl
  · exact D.invol _ _

theorem code_at (h : D.Extendible) (e : K) (r : Bool) (p : Run) (w : List C)
    (hne : w.getLast? ≠ some (E.tag e)) :
    (E.rounds h).code e p (w ++ E.anchor e r) = stream r p w.length := by
  cases r <;> simp [Rounds.code,rounds,anchor,stream,hne]

theorem grow_at (h : D.Extendible) (e : K) (r : Bool) (p : Run) (w : List C)
    (hne : w.getLast? ≠ some (E.tag e)) :
    (E.rounds h).grow e p (w ++ E.anchor e r) =
      (E.half h e r (stream r p) w).1 := by
  induction w with
  | nil =>
    cases r <;> simp [anchor,Rounds.grow,rounds,half,entry,stream,endSet]
  | cons i w ih =>
    have hn : w.getLast? ≠ some (E.tag e) := by
      cases w <;> simp_all only [List.getLast?_nil, List.getLast?_cons_cons,ne_eq,
        reduceCtorEq, not_false_eq_true]
    have no : ¬ (w ++ E.anchor e r = [] ∧ i = (E.rounds h).tag e) := by
      rintro ⟨hw,he⟩
      have hw' := (List.append_eq_nil_iff.mp hw).1
      subst w
      exact hne (congrArg some he)
    rw [List.cons_append,Rounds.grow,ite_eq_right no,ih hn,← List.cons_append,
      E.code_at h e r p _ hne]
    rfl

theorem half_eval (h : D.Extendible) (e : K) (r : Bool) (p : Run) (w : List C)
    (hne : w.getLast? ≠ some (E.tag e)) (hw : Path D.turn (E.origin h e r p) w) :
    (E.origin h e r p).val w = E.half h e r (stream r p) w := by
  have hc : (w ++ E.anchor e r).IsChain (· ≠ ·) := by
    cases r with
    | false => simpa [anchor] using hw.2
    | true =>
      apply hw.2.append (by simp [anchor])
      intro i hi j hj eq
      have : j = E.tag e := by simpa [anchor,eq_comm] using hj
      exact hne (hi.trans (congrArg some (eq.trans this)))
  have hl : Live D.turn ((E.rounds h).tree e p) (w ++ E.anchor e r) := by
    refine (live_append _ _ _).mpr ⟨hw.1,?_⟩
    cases r
    · trivial
    · exact ⟨trivial,(D.turn_ne_iff _ _).mpr ((E.rounds h).start e p).1⟩
  rw [origin,D.walk_eval,Rounds.tree,D.assembled_get _ _ _ hc hl]
  refine Prod.ext (E.grow_at h e r p w hne) ?_
  change (E.rounds h).free e (w ++ E.anchor e r)
    ((E.rounds h).code e p (w ++ E.anchor e r)) = _
  rw [E.code_at h e r p w hne]
  cases w <;> rfl

end Kinds
end Rules
end Paper2.Rooted
