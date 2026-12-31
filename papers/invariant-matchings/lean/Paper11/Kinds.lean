import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Paper11.Words
import Paper3.TreeSpace

/-!
# Paper 11: trees without marks and their slots (Section 6.1)

The unmarked trees are the points of the tree spaces `FullTree spec` of Paper 3. A `Kind d` is such a space together with the types of vertices that are
called terminals. A terminal has `d - 1` edges, every other vertex has `d`. So every vertex has `d` **slots**: its edges, named by their colors, and at a
terminal the place `none` of the missing mark.
-/

namespace Paper11

open Finset Function Paper3 Topology

/-- A space of rooted trees in which every vertex has `d` slots, with the types of the terminals. -/
structure Kind (d : ℕ) where
  spec : TreeSpec d
  term : spec.VType → Prop
  three_le : 3 ≤ d
  card : ∀ s ∈ spec.allowedStar, (univ.filter fun c => (s.2 c).isRight).card + (open Classical in if term s.1 then 1 else 0) = d

namespace Kind

variable {d : ℕ} (K : Kind d)

include K in
theorem pos_d : 0 < d := lt_of_lt_of_le (by norm_num) K.three_le

/-- The colors. -/
abbrev Col := K.spec.Col

/-- The unmarked trees. -/
abbrev T := TreeSpec.FullTree K.spec

variable {K}

/-- The vertex `w` belongs to the tree. -/
def Pres (x : K.T) (w : RWord K.Col) : Prop := (x.1.1 w).1 = true

/-- The type of the vertex `w`. -/
def typ (x : K.T) (w : RWord K.Col) : K.spec.VType := (x.1.1 w).2.1

theorem pres_nil (x : K.T) : Pres x RWord.nil := x.2.1.1

theorem pres_parent {x : K.T} {w : RWord K.Col} (h : Pres x w) : Pres x w.parent := by
  by_cases h0 : w = RWord.nil
  · rw [h0]; exact pres_nil x
  · exact x.2.1.2.2.1 w h0 h

theorem continuous_present (w : RWord K.Col) : Continuous fun x : K.T => (x.1.1 w).1 :=
  continuous_fst.comp ((continuous_apply w).comp (continuous_fst.comp continuous_subtypeVal))

theorem continuous_typ (w : RWord K.Col) : Continuous fun x : K.T => typ x w :=
  (continuous_fst.comp continuous_snd).comp ((continuous_apply w).comp (continuous_fst.comp continuous_subtypeVal))

/-- The trees with an edge of the color `c` at the root. -/
def act (c : K.Col) : Set K.T := {x | Pres x (RWord.single c)}

theorem isClopen_act (c : K.Col) : IsClopen (act (K := K) c) := (isClopen_discrete {true}).preimage (continuous_present _)

/-- Moving the root. -/
theorem pres_turn {c : K.Col} {x : K.T} (h : x ∈ act c) (w : RWord K.Col) : Pres (K.spec.fullTurn c x) w ↔ Pres x (w.step c) := by
  rw [Pres, Pres, K.spec.fullTurn_val_of_active c h]; rfl

theorem typ_turn {c : K.Col} {x : K.T} (h : x ∈ act c) (w : RWord K.Col) : typ (K.spec.fullTurn c x) w = typ x (w.step c) := by
  rw [typ, typ, K.spec.fullTurn_val_of_active c h]; rfl

open Classical in
/-- The slots of a vertex; none if the vertex does not belong to the tree. -/
noncomputable def slots (x : K.T) (w : RWord K.Col) : Finset (Option K.Col) :=
  univ.filter fun s => Pres x w ∧ (s = none → K.term (typ x w)) ∧ ∀ c, s = some c → Pres x (w.neighbor c)

theorem mem_slots {x : K.T} {w : RWord K.Col} {s : Option K.Col} :
    s ∈ slots x w ↔ Pres x w ∧ (s = none → K.term (typ x w)) ∧ ∀ c, s = some c → Pres x (w.neighbor c) := by
  classical
  rw [slots, mem_filter]
  exact and_iff_right (mem_univ _)

theorem none_mem_slots {x : K.T} {w : RWord K.Col} : none ∈ slots x w ↔ Pres x w ∧ K.term (typ x w) := by
  rw [mem_slots]
  exact ⟨fun h => ⟨h.1, h.2.1 rfl⟩, fun h => ⟨h.1, fun _ => h.2, fun c hc => by cases hc⟩⟩

theorem some_mem_slots {x : K.T} {w : RWord K.Col} {c : K.Col} : some c ∈ slots x w ↔ Pres x w ∧ Pres x (w.neighbor c) := by
  rw [mem_slots]
  exact ⟨fun h => ⟨h.1, h.2.2 c rfl⟩, fun h => ⟨h.1, fun h => absurd h (by simp), fun c' hc => by cases hc; exact h.2⟩⟩

theorem pres_of_mem {x : K.T} {w : RWord K.Col} {s : Option K.Col} (h : s ∈ slots x w) : Pres x w := (mem_slots.1 h).1

/-- The slot at the other end of an edge. -/
theorem some_mem_neighbor {x : K.T} {w : RWord K.Col} {c : K.Col} (h : some c ∈ slots x w) : some c ∈ slots x (w.neighbor c) := by
  rw [some_mem_slots] at h ⊢
  rw [RWord.neighbor_invol]; exact h.symm

theorem some_mem_of_last {x : K.T} {w : RWord K.Col} {c : K.Col} (hw : Pres x w) (hc : Wd.last w = some c) : some c ∈ slots x w :=
  some_mem_slots.2 ⟨hw, by rw [Wd.neighbor_last hc]; exact pres_parent hw⟩

/-- **Every vertex has `d` slots.** -/
theorem card_slots {x : K.T} {w : RWord K.Col} (h : Pres x w) : (slots x w).card = d := by
  classical
  have h1 := K.card _ (x.2.1.2.2.2.2 w h)
  have h2 : slots x w = (univ.filter fun c => ((K.spec.bareStarAt x.1.1 w).2 c).isRight).map Embedding.some ∪
      (if K.term (typ x w) then {none} else ∅) := by
    ext s
    rcases s with _ | c
    · rw [none_mem_slots]
      by_cases h3 : K.term (typ x w)
      · simp [h3, h]
      · simp [h3]
    · rw [some_mem_slots]
      have h3 : ((K.spec.bareStarAt x.1.1 w).2 c).isRight ↔ Pres x (w.neighbor c) := by
        rw [Pres, TreeSpec.bareStarAt]
        dsimp only
        by_cases h4 : (x.1.1 (w.neighbor c)).1 = true
        · simp [h4]
        · simp [h4]
      by_cases h4 : K.term (typ x w)
      · simp [h4, h, h3]
      · simp [h4, h, h3]
  rw [h2, card_union_of_disjoint, card_map]
  · refine Eq.trans ?_ h1
    congr 1
    change (if K.term (typ x w) then _ else _ : Finset (Option K.Col)).card = if K.term (typ x w) then 1 else 0
    split_ifs <;> rfl
  · rw [disjoint_left]
    intro s hs hs'
    split_ifs at hs' with h3
    · rw [mem_singleton] at hs'
      rw [hs'] at hs
      simp at hs
    · exact absurd hs' (notMem_empty _)

theorem slots_eq_empty {x : K.T} {w : RWord K.Col} (h : ¬ Pres x w) : slots x w = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ hs => h (pres_of_mem hs)

/-- The slots after the root was moved. -/
theorem slots_turn {c : K.Col} {x : K.T} (h : x ∈ act c) (w : RWord K.Col) : slots (K.spec.fullTurn c x) w = slots x (w.step c) := by
  ext s
  rcases s with _ | a
  · rw [none_mem_slots, none_mem_slots, pres_turn h, typ_turn h]
  · rw [some_mem_slots, some_mem_slots, pres_turn h, pres_turn h, RWord.step_neighbor_comm]

/-- The slots are read off a neighborhood of the vertex. -/
theorem isClopen_mem_slots (w : RWord K.Col) (s : Option K.Col) : IsClopen {x : K.T | s ∈ slots x w} := by
  have hp : ∀ v, IsClopen {x : K.T | Pres x v} := fun v => (isClopen_discrete {true}).preimage (continuous_present v)
  rcases s with _ | c
  · have h1 : {x : K.T | none ∈ slots x w} = {x | Pres x w} ∩ (fun x => typ x w) ⁻¹' {t | K.term t} := by ext x; exact none_mem_slots
    rw [h1]
    exact (hp w).inter ((isClopen_discrete _).preimage (continuous_typ w))
  · have h1 : {x : K.T | some c ∈ slots x w} = {x | Pres x w} ∩ {x | Pres x (w.neighbor c)} := by ext x; exact some_mem_slots
    rw [h1]
    exact (hp w).inter (hp _)

theorem isLocallyConstant_slots (w : RWord K.Col) : IsLocallyConstant fun x : K.T => slots x w := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨⋂ s : Option K.Col, {y | s ∈ slots y w ↔ s ∈ slots x w}, isOpen_iInter_of_finite fun s => ?_, Set.mem_iInter.2 fun s => Iff.rfl, fun y hy => ?_⟩
  · by_cases hs : s ∈ slots x w
    · simp only [hs, iff_true]; exact (isClopen_mem_slots w s).2
    · simp only [hs, iff_false]; exact (isClopen_mem_slots w s).compl.2
  · ext s; exact Set.mem_iInter.1 hy s

/-- The unmarked trees whose root is a terminal. -/
def terminals (K : Kind d) : Set K.T := {x | none ∈ slots x RWord.nil}

theorem isClopen_terminals : IsClopen K.terminals := isClopen_mem_slots _ _

end Kind

section Position

variable {α : Type*} {d : ℕ} (hd : 0 < d)

open Classical in
/-- The number of a slot in a set of `d` slots. -/
noncomputable def posIn (A : Finset α) (s : α) : Fin d := if h : A.card = d ∧ s ∈ A then A.equivFinOfCardEq h.1 ⟨s, h.2⟩ else ⟨0, hd⟩

theorem posIn_injOn {A : Finset α} (hA : A.card = d) : Set.InjOn (posIn hd A) A := by
  intro s hs t ht h
  rw [posIn, posIn, dite_eq_left ⟨hA, hs⟩, dite_eq_left ⟨hA, ht⟩] at h
  exact congrArg Subtype.val ((A.equivFinOfCardEq hA).injective h)

theorem posIn_surj {A : Finset α} (hA : A.card = d) (a : Fin d) : ∃ s ∈ A, posIn hd A s = a :=
  ⟨((A.equivFinOfCardEq hA).symm a).1, ((A.equivFinOfCardEq hA).symm a).2, by
    rw [posIn, dite_eq_left ⟨hA, ((A.equivFinOfCardEq hA).symm a).2⟩]; exact (A.equivFinOfCardEq hA).apply_symm_apply a⟩

end Position

end Paper11
