import Paper7.FineCutDecorRead

/-! # Paper 7 §11.2. Simultaneous stars with reflection on unused edges

The central half of each simple game uses the same decorated star. To
continue along an unused color, reflect the other half. In travel order
the word starts at the center, so discard initial unused colors until
the first active edge. This prescription delays exterior information by
at least one round and preserves every unused reflection simultaneously.
-/

noncomputable section
open Paper7.Threshold Paper2.Rooted Paper2.EdgeGame Function Classical
open Paper2.Rooted.Rules.Kinds (stream)
open Paper2.Marks (walk)
namespace Paper7.TreeGame.Fine.Decor
variable {n : ℕ} [NeZero n]

namespace Center
variable (s : Star n)

def role (c : Palette n) := decide (c ∈ s.inc)

def travel (u : Play (Palette n → ℕ)) : List (Palette n) → Label n
  | [] => central s
  | c::w => if s.has c then
      ((kinds n).half (extend n) c (!(role s c)) (branch u c) w.reverse).1.1
    else travel u w

def joint (u : Play (Palette n → ℕ)) (w : List (Palette n)) := travel s u w.reverse

theorem joint_edge (u : Play (Palette n → ℕ)) (c : Palette n) (w : List (Palette n))
    (h : s.has c) :
    joint s u (w ++ [c]) =
      ((kinds n).half (extend n) c (!(role s c)) (branch u c) w).1.1 := by
  simp [joint,travel,h]

theorem reflected (u : Play (Palette n → ℕ)) (c : Palette n) (w : List (Palette n))
    (h : ¬s.has c) : joint s u (w ++ [c]) = joint s u w := by
  simp [joint,travel,h]

theorem joint_prefix (u v : Play (Palette n → ℕ)) (w : List (Palette n))
    (h : ∀ j < w.length, u j = v j) : joint s u w = joint s v w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w c ih =>
    by_cases hc : s.has c
    · rw [joint_edge s u c w hc,joint_edge s v c w hc]
      have eq := (kinds n).half_prefix (extend n) c (!(role s c)) (branch u c) (branch v c) w
      rw [eq (fun k hk => congrFun (h k (by simp; omega)) c)]
    · rw [reflected s u c w hc,reflected s v c w hc]
      exact ih (fun j hj => h j (by simp; omega))

theorem allowed {c : Palette n} (h : s.has c) :
    (central s,role s c) ∈ (kinds n).endSet c (role s c) := by
  rcases h with hi | ho
  · have e : role s c = true := decide_eq_true hi
    rw [e]
    exact ⟨cenIn hi,rfl⟩
  · have e : role s c = false := decide_eq_false (fun h => s.unique h ho)
    rw [e]
    exact ⟨cenOut ho,rfl⟩

theorem joint_step (u : Play (Palette n → ℕ)) (w : List (Palette n)) (i : Palette n) :
    Opp (joint s u w) i (joint s u (i::w)) := by
  induction w using List.reverseRecOn with
  | nil =>
    change Opp (central s) i (joint s u ([] ++ [i]))
    by_cases h : s.has i
    · rw [joint_edge s u i [] h]
      exact ((kinds n).fit_ends (allowed s h) ((kinds n).half_root (extend n) i
        (!(role s i)) (branch u i))).2.2.2.1
    · rw [reflected s u i [] h]
      change Opp (central s) i (central s)
      have hi : i ∉ s.inc := fun hi => h (.inl hi)
      have ho : i ∉ s.out := fun ho => h (.inr ho)
      simp only [Opp,incoming,outgoing,hi,ho]
      simp
  | append_singleton w c ih =>
    rw [← List.cons_append]
    by_cases h : s.has c
    · rw [joint_edge s u c w h,joint_edge s u c (i::w) h]
      exact ((kinds n).half_step (extend n) _ _ _ _ i trivial).2.2.2.1
    · rw [reflected s u c w h,reflected s u c (i::w) h]
      exact ih

def parity (c : Palette n) : List (Palette n) → Bool
  | [] => role s c
  | _::w => !(parity c w)

def proposal (u : Play (Palette n → ℕ)) (c : Palette n) (w : List (Palette n)) :=
  ((joint s u w,parity s c w),false)

def view : View (Palette n) ℕ := fun c k t =>
  ((kinds n).realize_proposals c (fun z =>
    proposal s (Rules.Kinds.Star.pad k t) c (z.take k))).choose k

theorem entry (u : Play (Palette n → ℕ)) (c : Palette n) (w : List (Palette n)) :
    (kinds n).entry c (role s c) (center (view s) u c) w = proposal s u c w := by
  let k := w.length
  let t := before u k
  let a := (kinds n).anchor c (role s c)
  have hw : (w ++ a).length = k ∨ (w ++ a).length = k+1 := by
    unfold a
    cases role s c <;> simp [Rules.Kinds.anchor,k]
  have eq := ((kinds n).realize_proposals c (fun z =>
    proposal s (Rules.Kinds.Star.pad k t) c (z.take k))).choose_spec k (w ++ a) hw
  rw [show (w ++ a).take k = w by simp [k]] at eq
  refine eq.trans ?_
  have hj := joint_prefix s (Rules.Kinds.Star.pad k t) u w (fun l hl => by
    rw [Rules.Kinds.Star.pad,dite_eq_left hl]
    rfl)
  simp only [proposal,hj]

def run (c : Palette n) (u : Play (Palette n → ℕ)) : Run :=
  if role s c then (branch u c,center (view s) u c) else (center (view s) u c,branch u c)

def tree (c : Palette n) (u : Play (Palette n → ℕ)) :=
  (kinds n).origin (extend n) c (role s c) (run s c u)

theorem inside (c : Palette n) (u : Play (Palette n → ℕ)) :
    stream (role s c) (run s c u) = center (view s) u c := by
  cases h : role s c <;> simp [run,h,stream]

theorem outside (c : Palette n) (u : Play (Palette n → ℕ)) :
    stream (!(role s c)) (run s c u) = branch u c := by
  cases h : role s c <;> simp [run,h,stream]

theorem own (c : Palette n) (hc : s.has c) (u : Play (Palette n → ℕ)) (w : List (Palette n))
    (hn : w.getLast? ≠ some c) (hp : Path (rules n).turn (tree s c u) w) :
    (tree s c u).val w = proposal s u c w := by
  have eq (v : List (Palette n)) (hv : v.getLast? ≠ some c)
      (hl : Path (rules n).turn (tree s c u) v) :
      (tree s c u).val v = (kinds n).half (extend n) c (role s c) (center (view s) u c) v := by
    rw [tree,(kinds n).half_eval (extend n) _ _ _ _ hv hl,inside s]
  induction w with
  | nil =>
    rw [eq _ hn hp,Rules.Kinds.half,entry s]
    exact Prod.ext (Rules.accept_legal _ (allowed s hc)) rfl
  | cons i w ih =>
    have hne : w.getLast? ≠ some c := by
      cases w with
      | nil => simp
      | cons => exact hn
    have hw : Path (rules n).turn (tree s c u) w := ⟨hp.1.1,hp.2.tail⟩
    have e := ih hne hw
    rw [eq w hne hw] at e
    rw [eq _ hn hp,Rules.Kinds.half,entry s,e]
    have fit : (rules n).Fits (proposal s u c w).1 i (proposal s u c (i::w)).1 :=
      fits (joint_step s u w i) (by simp [parity])
    exact Prod.ext ((rules n).child_legal (extend n) fit) rfl

theorem trace (c : Palette n) (hc : s.has c) (u : Play (Palette n → ℕ)) (w : List (Palette n))
    (hp : Path (rules n).turn (tree s c u) w) : observe (tree s c u) w = joint s u w := by
  by_cases he : w.getLast? = some c
  · obtain ⟨v,rfl⟩ : ∃ v, v ++ [c] = w := ⟨w.dropLast,List.dropLast_append_getLast? _ he⟩
    have hn : v.getLast? ≠ some c := fun h => (List.isChain_append.mp hp.2).2.2 _ h _ rfl rfl
    have hv : Path (rules n).turn ((rules n).turn c (tree s c u)) v :=
      ⟨((live_append _ _ _).mp hp.1).1,(List.isChain_append.mp hp.2).1⟩
    have other : (rules n).turn c (tree s c u) =
        (kinds n).origin (extend n) c (!(role s c)) (run s c u) := (kinds n).other _ _ _ _
    unfold observe
    rw [joint_edge s u c v hc,← (rules n).turn_eval,other]
    rw [other] at hv
    rw [(kinds n).half_eval (extend n) _ _ _ _ hn hv,outside s]
  · rw [observe,own s c hc u w he hp]
    rfl

theorem common (u : Play (Palette n → ℕ)) {c d : Palette n} (hc : s.has c) (hd : s.has d) :
    forget (tree s c u) = forget (tree s d u) :=
  forget_eq _ _ fun w h k => (trace s c hc u w h).trans (trace s d hd u w k).symm

/-- Turning across any unused edge at the center leaves the full
decoration fixed, after forgetting the auxiliary parity. -/
theorem reflection (u : Play (Palette n → ℕ)) {c i : Palette n}
    (hc : s.has c) (hi : ¬s.has i) :
    turn i (forget (tree s c u)) = forget (tree s c u) := by
  rw [turn_forget]
  apply forget_eq
  intro w hx hy
  rw [trace s c hc u w hy]
  by_cases he : w.getLast? = some i
  · obtain ⟨v,rfl⟩ : ∃ v, v ++ [i] = w := ⟨w.dropLast,List.dropLast_append_getLast? _ he⟩
    have hv : Path (rules n).turn ((rules n).turn i ((rules n).turn i (tree s c u))) v :=
      ⟨((live_append _ _ _).mp hx.1).1,(List.isChain_append.mp hx.2).1⟩
    rw [(rules n).invol i] at hv
    rw [reflected s u i v hi,← trace s c hc u v hv]
    simp only [observe,← (rules n).turn_eval,(rules n).invol i (tree s c u)]
  · have hp : Path (rules n).turn (tree s c u) (w ++ [i]) := by
      refine ⟨(live_append _ _ _).mpr ⟨hx.1,?_⟩,
        List.isChain_append.mpr ⟨hx.2,by simp,?_⟩⟩
      · exact ⟨trivial,((rules n).turn_ne_iff _ _).mpr trivial⟩
      · intro a ha b hb e
        obtain rfl : i = b := Option.some.inj hb
        exact he (e ▸ ha)
    rw [← reflected s u i w hi,← trace s c hc u _ hp]
    simp only [observe,(rules n).turn_eval]

end Center
end Paper7.TreeGame.Fine.Decor
