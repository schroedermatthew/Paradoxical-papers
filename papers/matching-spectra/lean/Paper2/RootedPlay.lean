import Paper2.RootedCover

/-! Decoding the two half-trees in Appendix A.3. The final letter of a
reduced word records which side of the distinguished edge contains the
vertex. On the far side the round number is one less than the length. -/

noncomputable section
open Classical

namespace Paper2.Rooted
open Marks Position EdgeGame

variable {C S K : Type} {d : ℕ}

namespace Rules
variable (D : Rules C S d)

/-- A list of stars specified on words supplies consistent position
labels if every forward choice fits or simply repeats at a missing edge. -/
theorem valid_of_steps (a : List C → S)
    (h : ∀ i w, D.Fits (a w) i (a (i::w)) ∨ (¬ D.has (a w) i ∧ a (i::w) = a w)) :
    D.ValidLabels (fun w => a w.val) := by
  intro i w ha
  change D.Fits (a w.val) i (a (push i w).val)
  obtain ⟨_|⟨j,v⟩,hc⟩ := w
  · exact (h i []).resolve_right (fun hb => hb.1 ha)
  · by_cases hij : i = j
    · subst j
      change D.has (a (i::v)) i at ha
      have e : (push i ⟨i::v,hc⟩).val = v := by simp [push,pushList]
      rw [e]
      rcases h i v with ⟨h₁,h₂,h₃,h₄,h₅⟩ | ⟨hn,eq⟩
      · exact ⟨h₂,h₁,h₃.symm,h₅,h₄⟩
      · rw [eq] at ha
        exact (hn ha).elim
    · have e : (push i ⟨j::v,hc⟩).val = i::j::v := by simp [push,pushList,hij]
      rw [e]
      exact (h i (j::v)).resolve_right (fun hb => hb.1 ha)

theorem assembled_get {a : Position C → S} (ha : D.ValidLabels a)
    (bits : Position C → Bool) (w : List C) (hc : w.IsChain (· ≠ ·))
    (hl : Live D.turn (D.assemble ha bits) w) :
    (D.assemble ha bits).val w = (a ⟨w,hc⟩, bits ⟨w,hc⟩) := by
  have pos : walk (D.advance a) w root = ⟨w,hc⟩ := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      have hm := (D.turn_ne_iff i _).mp hl.2
      change D.has ((walk D.turn w _).val []).1 i at hm
      rw [D.walk_eval,List.nil_append] at hm
      have hx : D.has (a (walk (D.advance a) w root)) i := hm
      change D.advance a i (walk (D.advance a) w root) = _
      rw [show D.advance a i (walk (D.advance a) w root) = _ from ite_eq_left hx,
        ih hc.tail hl.1]
      apply Subtype.ext
      cases w with
      | nil => rfl
      | cons j v => simp [push,pushList,(List.isChain_cons_cons.mp hc).1]
  exact congrArg (fun q => (a q,bits q)) pos

theorem assembled_bit {a : Position C → S} (ha : D.ValidLabels a)
    (bits : Position C → Bool) (w : List C) (hc : w.IsChain (· ≠ ·))
    (hl : Live D.turn (D.assemble ha bits) w) :
    D.bit (walk D.turn w (D.assemble ha bits)) = bits ⟨w,hc⟩ := by
  rw [bit,D.walk_eval,List.nil_append,D.assembled_get ha bits w hc hl]

theorem measurable_assemble [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {Ω : Type*} [MeasurableSpace Ω] {a : Ω → Position C → S}
    (ha : ∀ z, D.ValidLabels (a z)) (bits : Ω → Position C → Bool)
    (ma : ∀ w, Measurable fun z => a z w) (mb : ∀ w, Measurable fun z => bits z w) :
    Measurable (fun z => D.assemble (ha z) (bits z)) := by
  have test (w : List C) (x : Position C) :
      Measurable (fun z => (a z (walk (D.advance (a z)) w x),
        bits z (walk (D.advance (a z)) w x))) := by
    induction w using List.reverseRecOn generalizing x with
    | nil => exact (ma x).prodMk (mb x)
    | append_singleton w i ih =>
      have h : MeasurableSet {z | D.has (a z x) i} :=
        ma x (Set.to_countable {s | D.has s i}).measurableSet
      let f := fun y z => (a z (walk (D.advance (a z)) w y),bits z (walk (D.advance (a z)) w y))
      have hc : Measurable (fun z => if D.has (a z x) i then f (push i x) z else f x z) :=
        Measurable.ite h (ih (push i x)) (ih x)
      convert! hc using 1
      funext z
      rw [walk_append]
      have e : walk (D.advance (a z)) [i] x = D.advance (a z) i x := rfl
      by_cases he : D.has (a z x) i <;> simp [e,advance,he,f]
  exact (measurable_pi_iff.mpr (fun w => test w root)).subtype_mk

/-- Initial endpoint choices are independent. At later levels each child
receives its own color, parent star, position, and one round code. -/
structure Rounds (K : Type) where
  tag : K → C
  source : K → ℕ → S
  target : K → ℕ → S
  init : ∀ e m n, D.Fits (source e m) (tag e) (target e n)
  left : ∀ e m, D.side (source e m) = false
  next : K → List C → C → ℕ → S → S
  steps : ∀ e w i m s, D.Fits s i (next e w i m s) ∨
    (¬ D.has s i ∧ next e w i m s = s)
  free : K → List C → ℕ → Bool
  reserved : ∀ e w (b : Bool), free e w b.toNat = b

namespace Rounds
variable {D} (F : D.Rounds K)

def code (e : K) (p : Run) (w : List C) : ℕ :=
  if w.getLast? = some (F.tag e) then p.2 (w.length-1) else p.1 w.length

def grow (e : K) (p : Run) : List C → S
  | [] => F.source e (p.1 0)
  | i::w => if w = [] ∧ i = F.tag e then F.target e (p.2 0)
            else F.next e w i (F.code e p (i::w)) (grow e p w)

theorem valid (e : K) (p : Run) :
    D.ValidLabels (fun w => F.grow e p w.val) := by
  apply D.valid_of_steps
  intro i w
  rw [grow]
  split
  next h =>
    obtain ⟨rfl,rfl⟩ := h
    exact Or.inl (F.init e _ _)
  · exact F.steps e w i _ _

def bits (e : K) (p : Run) (w : Position C) := F.free e w.val (F.code e p w.val)

def tree (e : K) (p : Run) := D.assemble (F.valid e p) (F.bits e p)

theorem start (e : K) (p : Run) :
    F.tree e p ∈ D.present (F.tag e) ∧ D.side (D.star (F.tree e p)) = false :=
  ⟨(F.init e (p.1 0) (p.2 0)).1,F.left e (p.1 0)⟩

theorem source_bits (e : K) (b : ℕ → Bool) (v : Play ℕ) :
    D.DepthBits (F.tree e (levelBits b,v)) (F.tag e) b := by
  intro w hc hl
  obtain ⟨hw,_,hne⟩ := List.isChain_append.mp hc
  have hlast : w.getLast? ≠ some (F.tag e) := fun he => hne _ he _ rfl rfl
  rw [tree,D.assembled_bit _ _ _ hw hl]
  simp only [bits,code,ite_eq_right hlast,levelBits,F.reserved]

theorem target_bits (e : K) (b : ℕ → Bool) (v : Play ℕ) :
    D.DepthBits (D.turn (F.tag e) (F.tree e (v,levelBits b))) (F.tag e) b := by
  intro w hc hl
  let p : Run := (v,levelBits b)
  have hx := (D.turn_ne_iff _ _).mpr (F.start e p).1
  have hw : Live D.turn (F.tree e p) (w ++ [F.tag e]) :=
    (live_append _ _ _).mpr ⟨hl,trivial,hx⟩
  change D.bit (walk D.turn w (walk D.turn [F.tag e] (F.tree e p))) = _
  rw [← walk_append,tree,D.assembled_bit _ _ _ hc hw]
  simp [bits,code,p,levelBits,F.reserved]

theorem measurable_code (e : K) (w : List C) : Measurable (fun p => F.code e p w) := by
  unfold code
  by_cases h : w.getLast? = some (F.tag e)
  · simp only [ite_eq_left h]
    exact (measurable_pi_apply _).comp measurable_snd
  · simp only [ite_eq_right h]
    exact (measurable_pi_apply _).comp measurable_fst

theorem measurable_tree [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] (e : K) :
    Measurable (F.tree e) := by
  have hg (w : List C) : Measurable (fun p => F.grow e p w) := by
    induction w with
    | nil =>
      exact (measurable_of_countable (F.source e)).comp
        ((measurable_pi_apply 0).comp measurable_fst)
    | cons i w ih =>
      simp only [grow]
      by_cases h : w = [] ∧ i = F.tag e
      · simp only [ite_eq_left h]
        exact (measurable_of_countable (F.target e)).comp
          ((measurable_pi_apply 0).comp measurable_snd)
      · simp only [ite_eq_right h]
        exact (measurable_of_countable (Function.uncurry (F.next e w i))).comp
          ((F.measurable_code e (i::w)).prodMk ih)
  exact D.measurable_assemble (F.valid e) (F.bits e) (fun w => hg w.val)
    fun w => (measurable_of_countable (F.free e w.val)).comp (F.measurable_code e w.val)

def decoder [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S] : D.Decoder K where
  tag := F.tag
  play e p := .inl (F.tree e p)
  borel e := measurable_inl.comp (F.measurable_tree e)
  start e p _ h := Sum.inl.inj h ▸ F.start e p
  left e b v _ h := Sum.inl.inj h ▸ F.source_bits e b v
  right e b v _ h := Sum.inl.inj h ▸ F.target_bits e b v

end Rounds

section TotalCoding

/-- A finite table supplies arbitrary proposals on all the positions
of the current layer. Outside the listed positions it has a default. -/
abbrev Table (C S : Type) := (Σ A : Finset (List C), A → S × Bool) × (S × Bool)

def lookup (t : Table C S) (w : List C) : S × Bool :=
  if h : w ∈ t.1.1 then t.1.2 ⟨w,h⟩ else t.2

def fallback (s : S) (b : Bool) : Table C S :=
  (⟨∅,fun _ => (s,b)⟩,(s,b))

/-- A kind fixes the color and the two admissible endpoint types.
The two stars on the distinguished edge can be chosen independently. -/
structure Kinds (K : Type) where
  tag : K → C
  src : K → Set S
  tgt : K → Set S
  src_exists : ∀ e, (src e).Nonempty
  tgt_exists : ∀ e, (tgt e).Nonempty
  compatible : ∀ e s t, s ∈ src e → t ∈ tgt e → D.Fits s (tag e) t
  side : ∀ e s, s ∈ src e → D.side s = false

def accept (U : Set S) (h : U.Nonempty) (s : S) := if s ∈ U then s else h.some

theorem accept_mem (U : Set S) (h : U.Nonempty) (s : S) : accept U h s ∈ U := by
  unfold accept
  split
  · assumption
  · exact h.some_mem

theorem accept_legal {U : Set S} (h : U.Nonempty) {s : S} (hs : s ∈ U) :
    accept U h s = s := ite_eq_left hs

def child (h : D.Extendible) (i : C) (s t : S) : S :=
  if he : D.has s i then accept {y | D.Fits s i y} (h s i he) t else s

theorem child_spec (h : D.Extendible) (i : C) (s t : S) :
    D.Fits s i (D.child h i s t) ∨ (¬ D.has s i ∧ D.child h i s t = s) := by
  unfold child
  split
  · exact Or.inl (accept_mem {y | D.Fits s i y} _ t)
  · exact Or.inr ⟨‹_›,rfl⟩

theorem child_legal (h : D.Extendible) {i : C} {s t : S} (ht : D.Fits s i t) :
    D.child h i s t = t := by
  rw [child,dite_eq_left ht.1]
  exact accept_legal _ ht

namespace Kinds
variable {D} [Finite C] [Finite S] (E : D.Kinds K)

/-- Reserve the two bit codes and enumerate every possible finite table. -/
def codec (e : K) := RoundCode.ofCountable (fallback (C := C) (E.src_exists e).some)

def proposal (e : K) (m : ℕ) := lookup ((E.codec e).decode m)

theorem proposal_surj (e : K) (A : Finset (List C)) (f : List C → S × Bool) :
    ∃ m, ∀ w ∈ A, E.proposal e m w = f w := by
  let t : Table C S := (⟨A,fun w => f w.val⟩,f [])
  refine ⟨(E.codec e).encode t,fun w hw => ?_⟩
  rw [proposal,RoundCode.decode_encode]
  exact dite_eq_left hw

def rounds (h : D.Extendible) : D.Rounds K where
  tag := E.tag
  source e m := accept (E.src e) (E.src_exists e) (E.proposal e m []).1
  target e m := accept (E.tgt e) (E.tgt_exists e) (E.proposal e m [E.tag e]).1
  init e _ _ := E.compatible e _ _ (accept_mem _ _ _) (accept_mem _ _ _)
  left e _ := E.side e _ (accept_mem _ _ _)
  next e w i m s := D.child h i s (E.proposal e m (i::w)).1
  steps _ _ _ _ _ := D.child_spec h _ _ _
  free e w m := (E.proposal e m w).2
  reserved e w b := by
    rw [proposal,RoundCode.reserved]
    simp [lookup,fallback]

/-- A single code realizes all prescribed stars and bits on a finite layer
when each prescribed star fits the data on entry to its vertex. -/
theorem layer_code (h : D.Extendible) (e : K) (A : Finset (List C))
    (a : List C → S) (b : List C → Bool) :
    ∃ m, (∀ w ∈ A, (E.rounds h).free e w m = b w) ∧
      ([] ∈ A → a [] ∈ E.src e → (E.rounds h).source e m = a []) ∧
      ([E.tag e] ∈ A → a [E.tag e] ∈ E.tgt e →
        (E.rounds h).target e m = a [E.tag e]) ∧
      ∀ i w, i::w ∈ A → D.Fits (a w) i (a (i::w)) →
        (E.rounds h).next e w i m (a w) = a (i::w) := by
  obtain ⟨m,hm⟩ := E.proposal_surj e A (fun w => (a w,b w))
  refine ⟨m,fun w hw => congrArg Prod.snd (hm w hw),?_,?_,?_⟩
  · intro hw hs
    simp only [rounds,hm _ hw]
    exact accept_legal _ hs
  · intro hw hs
    simp only [rounds,hm _ hw]
    exact accept_legal _ hs
  · intro i w hw hs
    simp only [rounds,hm _ hw]
    exact D.child_legal h hs

end Kinds
end TotalCoding


theorem star_at (x : D.Tree) (w : List C) : D.star (walk D.turn w x) = (x.val w).1 := by
  rw [star,D.walk_eval,List.nil_append]

theorem fits_at {x : D.Tree} {w : List C} {i : C}
    (hl : Live D.turn x (i::w)) : D.Fits (x.val w).1 i (x.val (i::w)).1 := by
  have h := (D.turn_ne_iff i _).mp hl.2
  obtain ⟨ht,hs,ha⟩ := D.neighbor _ _ h
  have hb := (D.neighbor _ _ ht).2.2
  rw [D.invol] at hb
  rw [← D.star_at x w,← D.star_at x (i::w)]
  exact ⟨h,ht,hs,ha,hb⟩

/-- Agreement on the actual vertices determines the entire code.
At every step delete a missing move or cancel a double move. -/
theorem eq_of_path_data {x y : D.Tree}
    (h : ∀ w, Path D.turn x w → x.val w = y.val w) : x = y := by
  have reduce (w : List C) : ∃ v, Path D.turn x v ∧
      walk D.turn w x = walk D.turn v x ∧ walk D.turn w y = walk D.turn v y := by
    induction w with
    | nil => exact ⟨[],⟨trivial,by simp⟩,rfl,rfl⟩
    | cons i w ih =>
      obtain ⟨v,hv,hx,hy⟩ := ih
      change ∃ z, Path D.turn x z ∧ D.turn i (walk D.turn w x) = _ ∧
        D.turn i (walk D.turn w y) = _
      rw [hx,hy]
      by_cases hi : walk D.turn v x ∈ D.present i
      · by_cases hr : v.head? = some i
        · cases v with
          | nil => simp at hr
          | cons j v =>
            obtain rfl : j = i := Option.some.inj hr
            exact ⟨v,⟨hv.1.1,hv.2.tail⟩,D.invol j _,D.invol j _⟩
        · exact ⟨i::v,⟨⟨hv.1,(D.turn_ne_iff i _).mpr hi⟩,
            List.isChain_cons.mpr ⟨fun j hj he => hr (he.symm ▸ hj),hv.2⟩⟩,rfl,rfl⟩
      · have ho : walk D.turn v y ∉ D.present i := by
          change ¬ D.has (D.star (walk D.turn v y)) i
          rw [D.star_at,← h v hv,← D.star_at]
          exact hi
        exact ⟨v,hv,D.absent _ _ hi,D.absent _ _ ho⟩
  apply Subtype.ext
  funext w
  obtain ⟨v,hv,hx,hy⟩ := reduce w
  have atRoot (z : D.Tree) (p : List C) : (walk D.turn p z).val [] = z.val p := by
    rw [D.walk_eval,List.nil_append]
  rw [← atRoot x w,← atRoot y w,hx,hy,atRoot,atRoot,h v hv]

namespace Kinds
variable {D} [Finite C] [Finite S] (E : D.Kinds K)

/-- A layer is finite even though the game uses natural numbers as codes.
Encode all words of lengths r and r+1. This covers both halves together. -/
theorem realize_proposals (e : K) (f : List C → S × Bool) :
    ∃ m : Play ℕ, ∀ r w, (w.length = r ∨ w.length = r+1) → E.proposal e (m r) w = f w := by
  let _ := Fintype.ofFinite C
  let W (r : ℕ) : Finset (List C) := Finset.univ.image (List.ofFn (n := r))
  have mem (w : List C) : w ∈ W w.length :=
    Finset.mem_image.mpr ⟨w.get,Finset.mem_univ _,List.ofFn_get w⟩
  choose m hm using fun r => E.proposal_surj e (W r ∪ W (r+1)) f
  refine ⟨m, fun r w hw => hm r w (Finset.mem_union.mpr ?_)⟩
  rcases hw with h | h
  · exact Or.inl (h ▸ mem w)
  · exact Or.inr (h ▸ mem w)

/-- Every legal tree with the specified endpoint stars is decoded by a
play. In particular the natural-number coding loses no allowed choices. -/
theorem realize_tree (h : D.Extendible) (e : K) (x : D.Tree)
    (hs : D.star x ∈ E.src e) (ht : D.star (D.turn (E.tag e) x) ∈ E.tgt e) :
    ∃ p, (E.rounds h).tree e p = x := by
  obtain ⟨m,hm⟩ := E.realize_proposals e x.val
  let p : Run := (m,m)
  have all (w : List C) :
      E.proposal e ((E.rounds h).code e p w) w = x.val w := by
    unfold Rounds.code
    split
    · exact hm _ w (by omega)
    · exact hm _ w (Or.inl rfl)
  have grow (w : List C) (hl : Live D.turn x w) :
      (E.rounds h).grow e p w = (x.val w).1 := by
    induction w with
    | nil =>
      change accept (E.src e) (E.src_exists e) (E.proposal e (m 0) []).1 = _
      rw [hm 0 [] (Or.inl rfl)]
      exact accept_legal _ hs
    | cons i w ih =>
      rw [Rounds.grow]
      split
      next htag =>
        obtain ⟨rfl,rfl⟩ := htag
        change accept (E.tgt e) (E.tgt_exists e) (E.proposal e (m 0) [E.tag e]).1 = _
        rw [hm 0 [E.tag e] (Or.inr rfl)]
        exact accept_legal _ ht
      · rw [ih hl.1]
        change D.child h i (x.val w).1
          (E.proposal e ((E.rounds h).code e p (i::w)) (i::w)).1 = _
        rw [all]
        exact D.child_legal h (D.fits_at hl)
  refine ⟨p, Eq.symm (D.eq_of_path_data ?_)⟩
  intro w hw
  have hy : Live D.turn ((E.rounds h).tree e p) w := by
    induction w with
    | nil => trivial
    | cons i w ih =>
      have hv := ih ⟨hw.1.1, hw.2.tail⟩
      refine ⟨hv,(D.turn_ne_iff _ _).mpr ?_⟩
      change D.has (D.star (walk D.turn w ((E.rounds h).tree e p))) i
      rw [D.star_at,Rounds.tree,D.assembled_get _ _ w hw.2.tail hv]
      change D.has ((E.rounds h).grow e p w) i
      rw [grow _ hw.1.1]
      exact (D.fits_at hw.1).1
  rw [Rounds.tree,D.assembled_get _ _ w hw.2 hy]
  exact Prod.ext (grow w hw.1).symm (congrArg Prod.snd (all w)).symm

end Kinds

end Rules
end Paper2.Rooted
