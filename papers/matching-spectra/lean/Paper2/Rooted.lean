import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Metrizable.Urysohn
import Paper2.RootedPaths

/-! A compact space of rooted trees with arbitrary finite local star rules.
S records the entire star and vertex type. A label in C includes the edge
data on which the two stars agree. The separate Bool coordinate is free.
Words are read from right to left, as in Paper2.Marks.walk. -/

namespace Paper2.Rooted
open Marks

structure Rules (C S : Type) (d : ℕ) where
  has : S → C → Prop
  side : S → Bool
  allowed : S → C → S → Prop
  bound : ∀ s, {i | has s i}.ncard ≤ d

variable {C S : Type} {d : ℕ}

abbrev Code (C S : Type) := List C → S × Bool

namespace Rules

variable (D : Rules C S d)

/-- Each absent move is a loop on descriptions. Crossing a present color
twice cancels, including in all possible subsequent observations. -/
def Legal (t : Code C S) : Prop :=
  (∀ w i, D.has (t w).1 i →
    D.has (t (i::w)).1 i ∧ D.side (t (i::w)).1 ≠ D.side (t w).1 ∧
      D.allowed (t w).1 i (t (i::w)).1) ∧
  (∀ w i u, ¬ D.has (t w).1 i → t (u ++ i::w) = t (u ++ w)) ∧
  ∀ w i u, t (u ++ i::i::w) = t (u ++ w)

abbrev Tree := {t : Code C S // D.Legal t}

def star (x : D.Tree) := (x.val []).1
def bit (x : D.Tree) := (x.val []).2
def present (i : C) : Set D.Tree := {x | D.has (D.star x) i}

def turn (i : C) (x : D.Tree) : D.Tree :=
  ⟨fun w => x.val (w ++ [i]), by
    refine ⟨fun w j => x.property.1 (w ++ [i]) j,?_,?_⟩
    · intro w j u h
      simpa only [List.append_assoc,List.cons_append] using x.property.2.1 (w ++ [i]) j u h
    · intro w j u
      simpa only [List.append_assoc,List.cons_append] using x.property.2.2 (w ++ [i]) j u⟩

theorem turn_eval (i : C) (x : D.Tree) (w) : (D.turn i x).val w = x.val (w ++ [i]) := rfl

theorem walk_eval (u : List C) (x : D.Tree) (w) :
    (walk D.turn u x).val w = x.val (w ++ u) := by
  induction u generalizing w with
  | nil => simp [walk]
  | cons i u ih =>
    change (D.turn i (walk D.turn u x)).val w = _
    rw [turn_eval,ih,List.append_assoc]
    rfl

theorem invol (i) : Function.Involutive (D.turn i) := by
  intro x
  apply Subtype.ext
  funext w
  rw [turn_eval,turn_eval,List.append_assoc]
  change x.val (w ++ [i,i]) = x.val w
  simpa only [List.append_nil] using x.property.2.2 [] i w

theorem absent (i : C) (x : D.Tree) (h : x ∉ D.present i) : D.turn i x = x := by
  apply Subtype.ext
  funext w
  rw [turn_eval]
  simpa only [List.append_nil] using x.property.2.1 [] i w h

theorem neighbor (i : C) (x : D.Tree) (h : x ∈ D.present i) :
    D.turn i x ∈ D.present i ∧ D.side (D.star (D.turn i x)) ≠ D.side (D.star x) ∧
    D.allowed (D.star x) i (D.star (D.turn i x)) :=
  x.property.1 [] i h

theorem turn_ne_iff (i : C) (x : D.Tree) :
    D.turn i x ≠ x ↔ x ∈ D.present i := by
  constructor
  · exact fun h => by_contra fun ha => h (D.absent i x ha)
  · exact fun h he => (D.neighbor i x h).2.1 (congrArg (D.side ∘ D.star) he)

/-- The universal coding map for a presentation by involutions and
compatible stars. This also supplies concrete witnesses to nonemptiness. -/
def fromAction {P : Type*} (τ : C → P → P) (label : P → S) (b : P → Bool)
    (hi : ∀ i, Function.Involutive (τ i))
    (hoff : ∀ i x, ¬ D.has (label x) i → τ i x = x)
    (hon : ∀ i x, D.has (label x) i →
      D.has (label (τ i x)) i ∧ D.side (label (τ i x)) ≠ D.side (label x) ∧
      D.allowed (label x) i (label (τ i x))) (x : P) : D.Tree :=
  ⟨fun w => (label (walk τ w x), b (walk τ w x)), by
    refine ⟨fun w i => hon i (walk τ w x),?_,?_⟩
    · intro w i u h
      have he : walk τ (i::w) x = walk τ w x := hoff i _ h
      simp only [walk_append,he]
    · intro w i u
      have he : walk τ (i::i::w) x = walk τ w x := hi i _
      simp only [walk_append,he]⟩

def bad : Set D.Tree := {x | Nonrigid D.turn x}
abbrev Rigid := ↥(D.badᶜ : Set D.Tree)
abbrev Repeated := ↥D.bad

theorem bad_invariant (i : C) (x : D.Tree) : D.turn i x ∈ D.bad ↔ x ∈ D.bad :=
  nonrigid_step_iff D.invol x i

section Topology

variable [TopologicalSpace S] [DiscreteTopology S]

theorem closed_legal : IsClosed {t | D.Legal t} := by
  have active (w : List C) (i : C) :
      IsClopen {t : Code C S | D.has (t w).1 i} :=
    (isClopen_discrete {s | D.has s i}).preimage (continuous_apply w).fst
  have condition (w : List C) (i : C) : IsClosed {t : Code C S | D.has (t w).1 i →
      D.has (t (i::w)).1 i ∧ D.side (t (i::w)).1 ≠ D.side (t w).1 ∧
      D.allowed (t w).1 i (t (i::w)).1} :=
    (isClosed_discrete {p : S × S | D.has p.1 i →
      D.has p.2 i ∧ D.side p.2 ≠ D.side p.1 ∧ D.allowed p.1 i p.2}).preimage
      ((continuous_apply w).fst.prodMk (continuous_apply (i::w)).fst)
  have stay (w : List C) (i : C) (u : List C) :
      IsClosed {t : Code C S | ¬ D.has (t w).1 i → t (u ++ i::w) = t (u ++ w)} := by
    have he : {t : Code C S | ¬ D.has (t w).1 i → t (u ++ i::w) = t (u ++ w)} =
        {t | D.has (t w).1 i} ∪ {t | t (u ++ i::w) = t (u ++ w)} := by
      ext t
      simp only [Set.mem_union,Set.mem_ofPred_eq]
      tauto
    rw [he]
    exact (active w i).1.union (isClosed_eq (continuous_apply _) (continuous_apply _))
  simp only [Legal,Set.ofPred_and,Set.ofPred_forall]
  exact (isClosed_iInter fun w => isClosed_iInter (condition w)).inter
    ((isClosed_iInter fun w => isClosed_iInter fun i => isClosed_iInter (stay w i)).inter
      (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply _) (continuous_apply _)))

instance [Finite S] : CompactSpace D.Tree :=
  isCompact_iff_compactSpace.mp D.closed_legal.isCompact

omit [DiscreteTopology S] in
theorem continuous_star : Continuous D.star :=
  ((continuous_apply []).comp continuous_subtypeVal).fst

omit [DiscreteTopology S] in
theorem continuous_bit : Continuous D.bit :=
  ((continuous_apply []).comp continuous_subtypeVal).snd

theorem clopen_present (i : C) : IsClopen (D.present i) :=
  (isClopen_discrete {s | D.has s i}).preimage D.continuous_star

omit [DiscreteTopology S] in
theorem continuous_turn (i : C) : Continuous (D.turn i) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro w
  exact (continuous_apply (w ++ [i])).comp continuous_subtypeVal

omit [DiscreteTopology S] in
def shift (i : C) : D.Tree ≃ₜ D.Tree where
  toFun := D.turn i
  invFun := D.turn i
  left_inv := D.invol i
  right_inv := D.invol i
  continuous_toFun := D.continuous_turn i
  continuous_invFun := D.continuous_turn i

theorem clopen_live (w : List C) : IsClopen {x | Live D.turn x w} := by
  induction w with
  | nil => simp [Live,isClopen_univ]
  | cons i w ih =>
    simp only [Live,D.turn_ne_iff,Set.ofPred_and]
    exact ih.inter ((D.clopen_present i).preimage (continuous_walk D.continuous_turn w))

end Topology


section Borel

variable [Finite C] [Finite S] [TopologicalSpace S] [DiscreteTopology S]
  [MeasurableSpace S] [BorelSpace S]

theorem measurable_bad : MeasurableSet D.bad := measurable_nonrigid D.continuous_turn

theorem measurable_rigid : MeasurableSet (D.badᶜ : Set D.Tree) := D.measurable_bad.compl

/-- Restrict rerooting to an invariant part. The colors in the domain
are precisely the labels in the star at the current root. -/
def moves (U : Set D.Tree) (inv : ∀ i x, x ∈ U → D.turn i x ∈ U) : Moves C U d where
  dom i := {x | x.val ∈ D.present i}
  step i x := ⟨⟨D.turn i x.val.val,inv i _ x.val.property⟩,
    (D.neighbor i _ x.property).1⟩
  legal i := measurable_subtypeVal (D.clopen_present i).2.measurableSet
  borel i := ((D.continuous_turn i).measurable.comp
    (measurable_subtypeVal.comp measurable_subtypeVal)).subtype_mk.subtype_mk
  inv i x := Subtype.ext (Subtype.ext (D.invol i x.val.val))
  bound x := D.bound (D.star x.val)

theorem moves_total (U : Set D.Tree) (inv : ∀ i x, x ∈ U → D.turn i x ∈ U)
    (i : C) (x : U) : ((D.moves U inv).total i x).val = D.turn i x.val := by
  by_cases h : x ∈ (D.moves U inv).dom i
  · rw [(D.moves U inv).total_on i ⟨x,h⟩]
    rfl
  · rw [Moves.total,dite_eq_right h,D.absent i _ h]

def rigidMoves : Moves C D.Rigid d :=
  D.moves D.badᶜ fun i x => (not_congr (D.bad_invariant i x)).mpr

def repeatedMoves : Moves C D.Repeated d :=
  D.moves D.bad fun i x => (D.bad_invariant i x).mpr

theorem rigid_total (i : C) (x : D.Rigid) :
    (D.rigidMoves.total i x).val = D.turn i x.val := D.moves_total _ _ _ x

theorem repeated_total (i : C) (x : D.Repeated) :
    (D.repeatedMoves.total i x).val = D.turn i x.val := D.moves_total _ _ _ x

theorem returns (x : D.Repeated) :
    ∃ w, HasReducedReturn D.repeatedMoves.total (walk D.repeatedMoves.total w x) :=
  lift_reduced D.repeatedMoves.inv_total Subtype.val_injective D.repeated_total
    (y := x) x.property

open Classical in
/-- The classification into rigid and repeated rooted types is Borel. -/
noncomputable def classify (x : D.Tree) : D.Rigid ⊕ D.Repeated :=
  if h : x ∈ D.bad then .inr ⟨x,h⟩ else .inl ⟨x,h⟩

open Classical in
theorem measurable_classify : Measurable D.classify :=
  Measurable.dite measurable_inr measurable_inl D.measurable_bad

end Borel

theorem classify_left (x : D.Rigid) : D.classify x.val = .inl x := by
  unfold classify
  rw [dite_eq_right x.property]

theorem classify_right (x : D.Repeated) : D.classify x.val = .inr x := by
  unfold classify
  rw [dite_eq_left x.property]

end Rules
end Paper2.Rooted
