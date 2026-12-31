import Paper7.TreeSpace
import Paper7.Games

/-! # Paper 7, §§3.3–3.4. Simultaneous games with mixed orientations

A single exterior branch supplies the observations needed by every other
game. In the auxiliary bipartite model each game assigns its own parity to
the center, according to the direction of its distinguished edge. We prove
equality of the underlying directed trees after discarding those parities.
The half coding and reduction argument use Paper 2, Appendix A.3. -/

noncomputable section
open Paper7.Threshold Paper2.Rooted Paper2.EdgeGame Function
open Paper2.Rooted.Rules.Kinds (stream)
open Paper2.Marks (walk)
namespace Paper7.TreeGame
variable {n : ℕ}

theorem forget_eq (x y : (D n).Tree)
    (h : ∀ w, Path (D n).turn x w → Path (D n).turn y w → observe x w = observe y w) :
    forget x = forget y := by
  have reduce (w : List (Palette n)) :
      ∃ v, Path (D n).turn x v ∧ Path (D n).turn y v ∧
        walk (D n).turn w x = walk (D n).turn v x ∧ walk (D n).turn w y = walk (D n).turn v y := by
    induction w with
    | nil => exact ⟨[],⟨trivial,by simp⟩,⟨trivial,by simp⟩,rfl,rfl⟩
    | cons i w ih =>
      obtain ⟨v,hv,hu,hx,hy⟩ := ih
      change ∃ z, _ ∧ _ ∧ (D n).turn i (walk (D n).turn w x) = _ ∧
        (D n).turn i (walk (D n).turn w y) = _
      rw [hx,hy]
      have same : walk (D n).turn v x ∈ (D n).present i ↔
          walk (D n).turn v y ∈ (D n).present i := by
        change ((D n).star (walk (D n).turn v x)).1.has i ↔
          ((D n).star (walk (D n).turn v y)).1.has i
        rw [(D n).star_at,(D n).star_at]
        exact iff_of_eq (congrArg (fun s => Star.has s i) (h _ hv hu))
      by_cases hi : walk (D n).turn v x ∈ (D n).present i
      · by_cases hr : v.head? = some i
        · cases v with
          | nil => simp at hr
          | cons j v =>
            obtain rfl : j = i := Option.some.inj hr
            exact ⟨v,⟨hv.1.1,hv.2.tail⟩,⟨hu.1.1,hu.2.tail⟩,(D n).invol j _,(D n).invol j _⟩
        · have hc : (i::v).IsChain (· ≠ ·) :=
            List.isChain_cons.mpr ⟨fun j hj e => hr (e.symm ▸ hj),hv.2⟩
          exact ⟨i::v,⟨⟨hv.1,((D n).turn_ne_iff _ _).mpr hi⟩,hc⟩,
            ⟨⟨hu.1,((D n).turn_ne_iff _ _).mpr (same.mp hi)⟩,hc⟩,rfl,rfl⟩
      · exact ⟨v,hv,hu,(D n).absent _ _ hi,(D n).absent _ _ (mt same.mpr hi)⟩
  apply Subtype.ext
  funext w
  obtain ⟨v,hv,hu,hx,hy⟩ := reduce w
  change ((x.val w).1).1 = ((y.val w).1).1
  rw [← (D n).star_at,← (D n).star_at,hx,hy,(D n).star_at,(D n).star_at]
  exact h v hv hu

variable [NeZero n]
def head (c : Palette n) (a b : Play ℕ) : X n :=
  forget ((E n).origin (extend n) c true (a,b))

theorem measurable_head (c : Palette n) : Measurable (uncurry (head c)) := by
  have hf : Measurable (forget (n := n)) := continuous_forget.measurable
  exact hf.comp (((D n).continuous_turn c).measurable.comp
    (((E n).rounds (extend n)).measurable_tree c))

namespace Star
variable (s : Star n)

def role (c : Palette n) := decide (c ∈ s.inc)

def joint (u : Play (Palette n → ℕ)) (w : List (Palette n)) : Star n :=
  match w.getLast? with
  | none => s
  | some c => ((E n).half (extend n) c (!s.role c) (branch u c) w.dropLast).1.1

theorem joint_edge (u : Play (Palette n → ℕ)) (c : Palette n) (w : List (Palette n)) :
    s.joint u (w ++ [c]) = ((E n).half (extend n) c (!s.role c) (branch u c) w).1.1 := by
  simp [joint]

theorem joint_prefix (u v : Play (Palette n → ℕ)) (w : List (Palette n))
    (h : ∀ j < w.length, u j = v j) : s.joint u w = s.joint v w := by
  cases w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w c =>
    rw [joint_edge,joint_edge]
    have eq := (E n).half_prefix (extend n) c (!s.role c) (branch u c) (branch v c) w
    rw [eq (fun k hk => congrFun (h k (by simp; omega)) c)]

theorem allowed {c : Palette n} (h : s.has c) :
    (s,s.role c) ∈ (E n).endSet c (s.role c) := by
  rcases h with hi | ho
  · have e : s.role c = true := decide_eq_true hi
    rw [e]
    exact ⟨hi,rfl⟩
  · have e : s.role c = false := decide_eq_false (fun h => s.unique h ho)
    rw [e]
    exact ⟨ho,rfl⟩

theorem joint_step (u : Play (Palette n → ℕ)) (w : List (Palette n)) (i : Palette n)
    (hi : (s.joint u w).has i) : Opp (s.joint u w) i (s.joint u (i::w)) := by
  cases w using List.reverseRecOn with
  | nil =>
    change Opp s i (s.joint u ([] ++ [i]))
    rw [s.joint_edge]
    exact ((E n).fit_ends (s.allowed hi) ((E n).half_root (extend n) i
      (!s.role i) (branch u i))).2.2.2.1
  | append_singleton w c =>
    rw [joint_edge] at hi
    rw [joint_edge,← List.cons_append,joint_edge]
    exact ((E n).half_step (extend n) _ _ _ _ i hi).2.2.2.1

def parity (c : Palette n) : List (Palette n) → Bool
  | [] => s.role c
  | _::w => !(parity c w)

def proposal (u : Play (Palette n → ℕ)) (c : Palette n) (w : List (Palette n)) :=
  ((s.joint u w,s.parity c w),false)

def view : View (Palette n) ℕ := fun c k t =>
  ((E n).realize_proposals c (fun z =>
    s.proposal (Rules.Kinds.Star.pad k t) c (z.take k))).choose k

theorem entry (u : Play (Palette n → ℕ)) (c : Palette n) (w : List (Palette n)) :
    (E n).entry c (s.role c) (center s.view u c) w = s.proposal u c w := by
  let k := w.length
  let t := before u k
  let a := (E n).anchor c (s.role c)
  have hw : (w ++ a).length = k ∨ (w ++ a).length = k+1 := by
    unfold a
    cases s.role c <;> simp [Rules.Kinds.anchor,k]
  have eq := ((E n).realize_proposals c (fun z =>
    s.proposal (Rules.Kinds.Star.pad k t) c (z.take k))).choose_spec k (w ++ a) hw
  rw [show (w ++ a).take k = w by simp [k]] at eq
  refine eq.trans ?_
  have hj := s.joint_prefix (Rules.Kinds.Star.pad k t) u w (fun l hl => by
    rw [Rules.Kinds.Star.pad,dite_eq_left hl]
    rfl)
  simp only [proposal,hj]

def run (c : Palette n) (u : Play (Palette n → ℕ)) : Run :=
  if s.role c then (branch u c,center s.view u c) else (center s.view u c,branch u c)

def tree (c : Palette n) (u : Play (Palette n → ℕ)) :=
  (E n).origin (extend n) c (s.role c) (s.run c u)

theorem inside (c : Palette n) (u : Play (Palette n → ℕ)) :
    stream (s.role c) (s.run c u) = center s.view u c := by
  cases h : s.role c <;> simp [run,h,stream]

theorem outside (c : Palette n) (u : Play (Palette n → ℕ)) :
    stream (!s.role c) (s.run c u) = branch u c := by
  cases h : s.role c <;> simp [run,h,stream]

theorem own (c : Palette n) (hc : s.has c) (u : Play (Palette n → ℕ)) (w : List (Palette n))
    (hn : w.getLast? ≠ some c) (hp : Path (D n).turn (s.tree c u) w) :
    (s.tree c u).val w = s.proposal u c w := by
  have eq (v : List (Palette n)) (hv : v.getLast? ≠ some c)
      (hl : Path (D n).turn (s.tree c u) v) :
      (s.tree c u).val v = (E n).half (extend n) c (s.role c) (center s.view u c) v := by
    rw [tree,(E n).half_eval (extend n) _ _ _ _ hv hl,s.inside]
  induction w with
  | nil =>
    rw [eq _ hn hp,Rules.Kinds.half,s.entry]
    exact Prod.ext (Rules.accept_legal _ (s.allowed hc)) rfl
  | cons i w ih =>
    have hne : w.getLast? ≠ some c := by
      cases w with
      | nil => simp
      | cons => exact hn
    have hw : Path (D n).turn (s.tree c u) w := ⟨hp.1.1,hp.2.tail⟩
    have e := ih hne hw
    have hi : (s.joint u w).has i := by
      change (D n).has (s.proposal u c w).1 i
      rw [← e]
      exact ((D n).fits_at hp.1).1
    rw [eq w hne hw] at e
    rw [eq _ hn hp,Rules.Kinds.half,s.entry,e]
    have fit : (D n).Fits (s.proposal u c w).1 i (s.proposal u c (i::w)).1 :=
      fits (s.joint_step u w i hi) (by simp [parity])
    exact Prod.ext ((D n).child_legal (extend n) fit) rfl

theorem trace (c : Palette n) (hc : s.has c) (u : Play (Palette n → ℕ)) (w : List (Palette n))
    (hp : Path (D n).turn (s.tree c u) w) : observe (s.tree c u) w = s.joint u w := by
  by_cases he : w.getLast? = some c
  · obtain ⟨v,rfl⟩ : ∃ v, v ++ [c] = w := ⟨w.dropLast,List.dropLast_append_getLast? _ he⟩
    have hn : v.getLast? ≠ some c := fun h => (List.isChain_append.mp hp.2).2.2 _ h _ rfl rfl
    have hv : Path (D n).turn ((D n).turn c (s.tree c u)) v :=
      ⟨((live_append _ _ _).mp hp.1).1,(List.isChain_append.mp hp.2).1⟩
    have other : (D n).turn c (s.tree c u) =
        (E n).origin (extend n) c (!s.role c) (s.run c u) := (E n).other _ _ _ _
    unfold observe
    rw [s.joint_edge,← (D n).turn_eval,other]
    rw [other] at hv
    rw [(E n).half_eval (extend n) _ _ _ _ hn hv,s.outside]
  · rw [observe,s.own c hc u w he hp]
    rfl

theorem common (u : Play (Palette n → ℕ)) {c d : Palette n} (hc : s.has c) (hd : s.has d) :
    forget (s.tree c u) = forget (s.tree d u) :=
  forget_eq _ _ fun w h k => (s.trace c hc u w h).trans (s.trace d hd u w k).symm

end Star

/-- §3.4. The same rooted type is at the center of all incoming and
outgoing games for every assignment of the exterior plays. -/
theorem realize (I O : Finset (Palette n)) (hi : I.card = n) (ho : O.card = n+1)
    (hd : Disjoint I O) : ∃ v : View (Palette n) ℕ, ∀ u, ∃ x : X n,
      (star x).inc = I ∧ (star x).out = O ∧
      (∀ c ∈ I, head c (branch u c) (center v u c) = x) ∧
      (∀ c ∈ O, head c (center v u c) (branch u c) = turn c x) := by
  let s : Star n := ⟨I,O,hi,ho,hd⟩
  obtain ⟨d,h⟩ := Finset.card_pos.mp (show 0 < O.card by omega)
  have hd' : s.has d := .inr h
  refine ⟨s.view,fun u => ?_⟩
  have e : star (forget (s.tree d u)) = s := s.trace d hd' u [] ⟨trivial,by simp⟩
  refine ⟨forget (s.tree d u),congrArg Star.inc e,congrArg Star.out e,?_,?_⟩
  · intro c hc
    have er : s.role c = true := decide_eq_true hc
    rw [← s.common u (.inl hc : s.has c) hd']
    simp only [Star.tree,Star.run,er,ite_true,head]
  · intro c hc
    have er : s.role c = false := decide_eq_false (fun hi => s.unique hi hc)
    rw [← s.common u (.inr hc : s.has c) hd',turn_forget,Star.tree]
    have other := (E n).other (extend n) c (s.role c) (s.run c u)
    change (D n).turn c _ = _ at other
    rw [other]
    simp only [Star.run,er,Bool.not_false,Bool.false_eq_true,ite_false,head]

end Paper7.TreeGame
