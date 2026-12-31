import Mathlib.Data.Set.Finite.List
import Paper2.OldLift

/-!
# Extending finite pieces of the rooted trees (§6.2)

For each tag start with the balanced pairing on disjoint copies of the
finite scheme. To impose one edge, exchange the two possible partners
by conjugation. This leaves all previously imposed pairs intact.
-/

noncomputable section
open Classical
namespace Paper2.Rooted.Scheme
open Marks

variable {S K I P : Type} {d : ℕ} {M : Menu S K I d}

/-- Extend a partial matching on the live ports of one tag. -/
theorem complete_pairing [Finite P] (live : P → Prop) (side : P → Bool)
    (f : P → P) (hi : Function.Involutive f) (hoff : ∀ x, ¬live x → f x = x)
    (hon : ∀ x, live x → live (f x) ∧ side (f x) ≠ side x)
    (R : P → P → Prop) (hs : ∀ x y, R x y → R y x)
    (hu : ∀ x y z, R x y → R x z → y = z)
    (hr : ∀ x y, R x y → live x ∧ side y ≠ side x) :
    ∃ g : P → P, Function.Involutive g ∧ (∀ x, ¬live x → g x = x) ∧
      (∀ x, live x → live (g x) ∧ side (g x) ≠ side x) ∧ ∀ x y, R x y → g x = y := by
  let := Fintype.ofFinite P
  have step (s : Finset P) :
      ∃ g : P → P, Function.Involutive g ∧ (∀ x, ¬live x → g x = x) ∧
        (∀ x, live x → live (g x) ∧ side (g x) ≠ side x) ∧
        ∀ x ∈ s, ∀ y, R x y → g x = y := by
    induction s using Finset.induction_on with
    | empty => exact ⟨f, hi, hoff, hon, by simp⟩
    | @insert x s _ ih =>
      obtain ⟨g, hg, off, on, fixed⟩ := ih
      by_cases h : ∀ y, R x y → g x = y
      · refine ⟨g, hg, off, on, ?_⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact h
        · exact fixed _ hz
      push Not at h
      obtain ⟨y, hxy, hn⟩ := h
      obtain ⟨hx, hyx⟩ := hr _ _ hxy
      have hy := (hr _ _ (hs _ _ hxy)).1
      obtain ⟨hx', hxg⟩ := on _ hx
      have hside : side (g x) = side y := by
        cases hb : side x <;> simp [hb] at hyx hxg <;> simp [hxg,hyx]
      let t := Equiv.swap y (g x)
      have tt (z) : t (t z) = z := Equiv.swap_apply_self _ _ _
      have preserve (z) : (live (t z) ↔ live z) ∧ side (t z) = side z := by
        by_cases h₁ : z = y
        · subst z
          simp [t,hx',hy,hside]
        by_cases h₂ : z = g x
        · subst z
          simp [t,hx',hy,hside]
        rw [show t z = z from Equiv.swap_apply_of_ne_of_ne h₁ h₂]
        exact ⟨Iff.rfl,rfl⟩
      have keep (u v) (h : R u v) (he : g u = v) : t u = u := by
        apply Equiv.swap_apply_of_ne_of_ne
        · intro e
          subst u
          have hv : v = x := hu _ _ _ h (hs _ _ hxy)
          exact hn ((congrArg g (he.trans hv)).symm.trans (hg y))
        · intro e
          subst u
          rw [hg] at he
          subst v
          exact hn (hu _ _ _ (hs _ _ h) hxy)
      refine ⟨fun z => t (g (t z)), fun z => ?_, fun z hz => ?_, fun z hz => ?_, ?_⟩
      · simp only [tt, hg _]
      · change t (g (t z)) = z
        rw [off _ (mt (preserve z).1.mp hz), tt]
      · obtain ⟨h₁,h₂⟩ := on _ ((preserve z).1.mpr hz)
        exact ⟨(preserve _).1.mpr h₁, by rwa [(preserve _).2, ← (preserve z).2]⟩
      · intro u hmem v huv
        change t (g (t u)) = v
        rcases Finset.mem_insert.mp hmem with heq | hmem
        · subst u
          have htx : t x = x := Equiv.swap_apply_of_ne_of_ne
            (fun e => hyx (congrArg side e.symm)) (fun e => hxg (congrArg side e.symm))
          rw [htx, show t (g x) = y from Equiv.swap_apply_right _ _]
          exact hu _ _ _ hxy huv
        · have he := fixed u hmem v huv
          have hv : g v = u := he ▸ hg u
          rw [keep _ _ huv he, he, keep _ _ (hs _ _ huv) hv]
  obtain ⟨g,hg,ho,hl,hf⟩ := step Finset.univ
  exact ⟨g,hg,ho,hl,fun x => hf x (Finset.mem_univ _)⟩

variable [Finite P] (A : Scheme M P)

/-- The finite rooted fragment embeds in copies of the original scheme.
Every transition with both ends in the fragment is respected, including
the loops for absent tags. -/
theorem realize_fragment (ha : Function.Surjective A.label) (F : Finset M.rules.Full) :
    ∃ (Q : Type) (_ : Fintype Q) (B : Scheme M Q) (e : F ↪ Q),
      (∀ x, B.label (e x) = M.state x.val) ∧
      ∀ (k : M.tags) (x y : F), M.rules.move k x.val = y.val → B.perm k (e x) = e y := by
  choose pick hp using ha
  let Q := P × F
  let e : F ↪ Q := ⟨fun x => (pick (M.state x.val), x), fun _ _ h => congrArg Prod.snd h⟩
  let label (p : Q) := A.label p.1
  have lab (x : F) : label (e x) = M.state x.val := hp _
  let R (k : M.tags) (p q : Q) := ∃ x y : F, p = e x ∧ q = e y ∧
    M.rules.has (M.state x.val) k ∧ M.rules.move k x.val = y.val
  have pair (k : M.tags) :
      ∃ f : Q → Q, Function.Involutive f ∧
        (∀ x, ¬M.rules.has (label x) k → f x = x) ∧
        (∀ x, M.rules.has (label x) k →
          M.rules.has (label (f x)) k ∧ M.side (label (f x)) ≠ M.side (label x)) ∧
        ∀ x y, R k x y → f x = y := by
    refine complete_pairing (fun p : Q => M.rules.has (label p) k) (M.side ∘ label)
      (fun p : Q => (A.perm k p.1, p.2))
      (fun p => Prod.ext (A.invol k _) rfl) (fun p h => Prod.ext (A.off k _ h) rfl)
      (fun p => A.on k p.1) (R k) ?_ ?_ ?_
    · rintro _ _ ⟨x,y,rfl,rfl,hx,hxy⟩
      refine ⟨y,x,rfl,rfl,?_,?_⟩
      · rw [← hxy]
        exact (M.rules.neighbor k _ hx).1
      · rw [← hxy, M.rules.move_invol]
    · rintro _ _ _ ⟨x,y,rfl,rfl,_,hxy⟩ ⟨u,v,he,rfl,_,huv⟩
      obtain rfl := e.injective he
      exact congrArg e (Subtype.ext (hxy.symm.trans huv))
    · rintro _ _ ⟨x,y,rfl,rfl,hx,hxy⟩
      simp only [Function.comp_apply, lab, ← hxy]
      exact ⟨hx, (M.rules.neighbor k _ hx).2.1⟩
  choose f hin hoff hon he using pair
  refine ⟨Q, Fintype.ofFinite Q, ⟨label,f,hin,hoff,hon⟩, e, lab, ?_⟩
  intro k x y hxy
  by_cases hx : M.rules.has (M.state x.val) k
  · exact he k _ _ ⟨x,y,rfl,rfl,hx,hxy⟩
  · have eq : x = y := Subtype.ext ((M.rules.move_absent k x.val hx).symm.trans hxy)
    exact (hoff k (e x) (by rwa [lab])).trans (congrArg e eq)

/-- The finite model reads the whole marked input ball, including all
bits and markings of the vertices reached by the tested words. The map
back to the marked space is specified only on the tested ball. -/
theorem realize_ball [Finite S] (ha : Function.Surjective A.label) (z : M.rules.Full) (n : ℕ) :
    ∃ (Q : Type) (_ : Fintype Q) (B : Scheme M Q) (q : Q) (r : Q → M.rules.Full),
      ∀ w : List M.tags, w.length ≤ n →
        B.label (walk B.perm w q) = (z.val.1.val w).1 ∧
        r (walk B.perm w q) = walk M.rules.move w z := by
  let W := {w : List M.tags // w.length ≤ n}
  let : Finite W := List.finite_length_le _ _
  let f (w : W) := walk M.rules.move w.val z
  let F := (Set.finite_range f).toFinset
  let v (w : List M.tags) (h : w.length ≤ n) : F :=
    ⟨walk M.rules.move w z, (Set.finite_range f).mem_toFinset.mpr ⟨⟨w,h⟩,rfl⟩⟩
  obtain ⟨Q, _, B, e, he, hm⟩ := A.realize_fragment ha F
  let q := e (v [] (Nat.zero_le _))
  have : Nonempty F := ⟨v [] (Nat.zero_le _)⟩
  let r (u : Q) := (Function.invFun e u).val
  have follow (w : List M.tags) (h : w.length ≤ n) :
      walk B.perm w q = e (v w h) := by
    induction w with
    | nil => rfl
    | cons k w ih =>
      have hw : w.length ≤ n := Nat.le_of_succ_le h
      change B.perm k (walk B.perm w q) = _
      rw [ih hw]
      exact hm k _ _ rfl
  refine ⟨Q, inferInstance, B, q, r, fun w h => ?_⟩
  rw [follow w h, he]
  constructor
  · change M.rules.star (walk M.rules.move w z).val.1 = _
    rw [M.rules.forget_walk, Rules.star, M.rules.walk_eval, List.nil_append]
  · unfold r
    rw [Function.leftInverse_invFun e.injective]

/-- Delete inactive steps and successive equal tags, keeping the
endpoint and never increasing the length. -/
theorem reduce_walk {X C : Type} {τ : C → X → X}
    (hi : ∀ i, Function.Involutive (τ i)) (x : X) (w : List C) :
    ∃ v, v.length ≤ w.length ∧ Path τ x v ∧ walk τ v x = walk τ w x := by
  induction w with
  | nil => exact ⟨[],le_rfl,⟨trivial,by simp⟩,rfl⟩
  | cons k w ih =>
    obtain ⟨v, hl, hp, he⟩ := ih
    change ∃ u, u.length ≤ (k :: w).length ∧ Path τ x u ∧
      walk τ u x = τ k (walk τ w x)
    rw [← he]
    by_cases ha : τ k (walk τ v x) = walk τ v x
    · exact ⟨v, Nat.le_succ_of_le hl, hp, ha.symm⟩
    by_cases hc : (k :: v).IsChain (· ≠ ·)
    · exact ⟨k::v, Nat.succ_le_succ hl, ⟨⟨hp.1, ha⟩,hc⟩,rfl⟩
    cases v with
    | nil => simp at hc
    | cons i v =>
      have heq : k = i := by
        by_contra hn
        exact hc (List.isChain_cons_cons.mpr ⟨hn,hp.2⟩)
      subst i
      exact ⟨v, Nat.le_succ_of_le (Nat.le_of_succ_le hl), ⟨hp.1.1,hp.2.tail⟩,
        (hi k (walk τ v x)).symm⟩

omit [Finite P] in
theorem walk_fst {a : ℕ} (g : M.tags ↪ Fin a) (F : Motion a)
    (w : List M.tags) (x : P × F.X) :
    (walk (A.act g F) w x).1 = walk A.perm w x.1 := by
  apply map_walk (f := Prod.fst)
  intro i y
  by_cases hy : M.rules.has (A.label y.1) i
  · exact congrArg Prod.fst (show A.act g F i y = _ from ite_eq_left hy)
  · rw [show A.act g F i y = y from ite_eq_right hy, A.off _ _ hy]

/-- Read a prescribed ball in a finite scheme. The marks on that ball
remain proper in every free lift. We first match a ball of twice the
radius to include all intermediate points of the tested paths. -/
theorem realize_marked_ball [Finite S] (ha : Function.Surjective A.label)
    (z : M.rules.Full) (n : ℕ) :
    ∃ (Q : Type) (_ : Fintype Q) (B : Scheme M Q) (q : Q) (b : Q → Bool)
      (on : Q → Prop) (l : Q → ∀ j, Palette d j),
      (∀ w : List M.tags, w.length ≤ n →
        B.label (walk B.perm w q) = (z.val.1.val w).1 ∧
        b (walk B.perm w q) = (z.val.1.val w).2 ∧ on (walk B.perm w q) ∧
        ∀ j, l (walk B.perm w q) j = z.val.2 w j) ∧
      (∀ (k : ℕ) (g : M.tags ↪ Fin k) (F : Motion k) (j : ℕ), j ≤ n →
        ∀ x y : Q × F.X, y ∈ near (B.act g F) j x → on x.1 → on y.1 →
          l x.1 j ≠ l y.1 j) := by
  obtain ⟨Q, _, B, q, r, h⟩ := A.realize_ball ha z (n+n)
  let b (p : Q) := (r p).val.1.val [] |>.2
  let on (p : Q) := ∃ w : List M.tags, w.length ≤ n ∧ walk B.perm w q = p
  let l (p : Q) := (r p).val.2 []
  have mark (w : List M.tags) (hw : w.length ≤ n+n) :
      l (walk B.perm w q) = z.val.2 w := by
    unfold l
    rw [(h _ hw).2, M.rules.marks_walk, List.nil_append]
  refine ⟨Q, inferInstance, B, q, b, on, l, ?_, ?_⟩
  · intro w hw
    have hw' : w.length ≤ n+n := by omega
    refine ⟨(h w hw').1, ?_, ⟨w,hw,rfl⟩, congrFun (mark _ hw')⟩
    unfold b
    rw [(h _ hw').2, M.rules.forget_walk, M.rules.walk_eval, List.nil_append]
  · rintro k g F j hj x y ⟨hne, u, hu, hu'⟩ ⟨w, hw, hx⟩ _
    obtain ⟨v,hv,hp,he⟩ := reduce_walk (B.inv g F) x u
    have hn : v ≠ [] := by
      rintro rfl
      exact hne (he.trans hu').symm
    have proj (t : List M.tags) :
        (walk (B.act g F) t x).1 = walk B.perm (t ++ w) q := by
      rw [B.walk_fst,walk_append,hx]
    have live (t : List M.tags) (ht : t.length ≤ j) (hl : Live (B.act g F) x t) :
        Live M.rules.turn (walk M.rules.turn w z.val.1) t := by
      induction t with
      | nil => trivial
      | cons i t ih =>
        have ht' := Nat.le_of_succ_le ht
        refine ⟨ih ht' hl.1, (M.rules.turn_ne_iff _ _).mpr ?_⟩
        have ha : M.rules.has (B.label (walk (B.act g F) t x).1) i := by
          by_contra h'
          exact hl.2 (ite_eq_right h')
        rw [proj, (h (t ++ w) (by rw [List.length_append]; omega)).1] at ha
        rw [← walk_append]
        change M.rules.has (M.rules.star _) i
        rw [Rules.star, M.rules.walk_eval, List.nil_append]
        exact ha
    have hy : y.1 = walk B.perm (v ++ w) q := by
      rw [← hu', ← he, proj]
    rw [← hx,hy,mark _ (by omega),mark _ (by rw [List.length_append]; omega)]
    exact (z.property.2.2 w v j hn (hv.trans hu) hp.2
      (live v (hv.trans hu) hp.1)).symm

end Paper2.Rooted.Scheme
