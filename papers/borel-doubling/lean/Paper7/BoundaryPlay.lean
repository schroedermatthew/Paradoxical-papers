import Paper7.TreeJoint
import Paper7.BarrierGraft

/-! # Paper 7, §§8.3 and 11.2. Plugging exterior strategies into a star

Leave the branch directed back toward the interior arbitrary. Solving for
the other branches gives a response using only earlier inputs. -/

noncomputable section
open Function Paper7.Threshold Paper2.EdgeGame Classical
namespace Paper7.TreeGame

abbrev Stream := Play ℕ

def Causal (f : Stream → Stream) : Prop :=
  ∀ (x y : Stream) (r : ℕ), (∀ j ≤ r, x j = y j) → f x r = f y r

theorem causal_first (σ : First ℕ) : Causal (againstSecond σ) := by
  intro x y r h
  exact congrArg (σ r) (funext fun j => h j (Nat.le_of_lt j.isLt))

theorem causal_second (τ : Second ℕ) : Causal (againstFirst τ) := by
  intro x y r h
  exact congrArg (τ r) (funext fun j => h j (Nat.le_of_lt_succ j.isLt))

variable {C : Type} (v : View C ℕ)

theorem center_congr (u w : Play (C → ℕ)) (c : C) (r : ℕ) (h : ∀ j < r, u j = w j) :
    center v u c r = center v w c r :=
  congrArg (v c r) (funext fun j => h j j.isLt)

theorem combine (f : C → Stream → Stream) (hf : ∀ c, Causal (f c)) :
    ∃ u : Play (C → ℕ), ∀ c, branch u c = f c (center v u c) := by
  let F (r : ℕ) (t : Fin r → C → ℕ) (c : C) :=
    f c (center v (Paper2.Rooted.Rules.Kinds.Star.pad r t) c) r
  obtain ⟨u,hu⟩ := simultaneous F
  refine ⟨u,fun c => ?_⟩
  funext r
  refine (congrFun (hu r) c).trans (hf c _ _ _ ?_)
  intro j hj
  apply center_congr
  intro k hk
  rw [Paper2.Rooted.Rules.Kinds.Star.pad,dite_eq_left (hk.trans_le hj)]
  rfl

theorem plug (c : C) (f : C → Stream → Stream) (hf : ∀ i, Causal (f i)) :
    ∃ g : Stream → Stream, Causal g ∧ ∀ x : Stream, ∃ u : Play (C → ℕ),
      branch u c = x ∧ g x = center v u c ∧ ∀ i, i ≠ c → branch u i = f i (center v u i) := by
  let F (x : Stream) (i : C) : Stream → Stream := if i = c then fun _ => x else f i
  have hF (x : Stream) (i : C) : Causal (F x i) := by
    unfold F
    split
    · exact fun _ _ _ _ => rfl
    · exact hf i
  choose u hu using fun x => combine v (F x) (hF x)
  have back (x) : branch (u x) c = x := by rw [hu]; simp [F]
  have other (x i) (hi : i ≠ c) : branch (u x) i = f i (center v (u x) i) := by
    rw [hu]; simp [F,hi]
  refine ⟨fun x => center v (u x) c,?_,fun x => ⟨u x,back x,rfl,other x⟩⟩
  intro x y r h
  apply center_congr
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    funext i
    change branch (u x) i k = branch (u y) i k
    by_cases he : i = c
    · rw [he,back,back,h k hk.le]
    rw [other _ i he,other _ i he]
    apply hf i
    intro j hj
    exact center_congr _ _ _ _ _ fun l hl => ih l (hl.trans_le hj) ((hl.trans_le hj).trans hk)

variable {n : ℕ} [NeZero n]

def atEnd (c : Palette n) (b : Bool) (a v : Stream) : X n :=
  if b then head c v a else turn c (head c a v)

theorem atEnd_flip (c : Palette n) (b : Bool) (a v : Stream) :
    atEnd c (!b) v a = turn c (atEnd c b a v) := by
  cases b <;> simp [atEnd, invol c _]

theorem atEnd_color (c : Palette n) (b : Bool) (a v : Stream) :
    (star (atEnd c b a v)).has c ∧ (star (atEnd c b a v)).role c = b := by
  have tails (x y : Stream) : c ∈ (star (turn c (head c x y))).out := by
    have e := (E n).other (extend n) c true (x,y)
    change (D n).turn c _ = _ at e
    rw [head,turn_forget,e]
    have he := (E n).half_eval (extend n) c false (x,y) [] (by simp) ⟨trivial,by simp⟩
    change c ∈ ((((E n).origin (extend n) c false (x,y)).val []).1.1.out)
    rw [he]
    exact ((E n).half_root (extend n) c false _).1
  cases b with
  | false =>
    have h := tails a v
    exact ⟨.inr h,decide_eq_false (fun e => (star _).unique e h)⟩
  | true =>
    have h := tails v a
    rw [linked, invol c _] at h
    exact ⟨.inl h,decide_eq_true h⟩

theorem Star.match_all (s : Star n) (u : Play (Palette n → ℕ)) :
    ∃ x : X n, star x = s ∧ ∀ i, s.has i →
      atEnd i (s.role i) (center s.view u i) (branch u i) = x := by
  obtain ⟨c,hc⟩ := Finset.card_pos.mp (show 0 < s.out.card by rw [s.sizeOut]; omega)
  have h : s.has c := .inr hc
  refine ⟨forget (s.tree c u),s.trace c h u [] ⟨trivial,by simp⟩,fun i hi => ?_⟩
  rw [← s.common u hi h]
  cases hr : s.role i
  · simp only [atEnd, Bool.false_eq_true, ite_false,head,turn_forget,tree,run,hr]
    exact congrArg forget ((E n).other (extend n) i true _)
  · simp only [atEnd,ite_true,head,tree,run,hr]

end Paper7.TreeGame
