import Paper7.TreeStar

/-! # Paper 7, §3.1. The compact space of rooted types

Words are applied from right to left. Agreement of observations at every
word of length at most r records the star at each vertex through depth r.
Absent colors do nothing and a repeated color cancels. -/

noncomputable section
open Paper7.Threshold Paper2.Rooted Function Set
open Paper7.Arrays.Example (Γ Alphabet Factor gen step step_mul_self step_generates)
open Paper2.Marks (walk walk_append)
namespace Paper7.TreeGame

variable {n : ℕ}

def observe (x : (D n).Tree) (w : List (Palette n)) := (x.val w).1.1
abbrev X (n : ℕ) := ↥(range (observe (n := n)))
def forget (x : (D n).Tree) : X n := ⟨observe x,mem_range_self _⟩

theorem onto : Surjective (forget (n := n)) := by
  rintro ⟨_,x,rfl⟩
  exact ⟨x,rfl⟩

def star (x : X n) : Star n := x.val []

def turn (c : Palette n) (x : X n) : X n :=
  ⟨fun w => x.val (w ++ [c]),by
    obtain ⟨y,rfl⟩ := onto x
    exact ⟨(D n).turn c y,rfl⟩⟩

@[simp] theorem turn_forget (c : Palette n) (x : (D n).Tree) :
    turn c (forget x) = forget ((D n).turn c x) := rfl

theorem invol (c : Palette n) : Involutive (turn c) := by
  intro x
  obtain ⟨y,rfl⟩ := onto x
  simp only [turn_forget, (D n).invol c y]

theorem absent {c : Palette n} {x : X n} (h : ¬ (star x).has c) : turn c x = x := by
  obtain ⟨y,rfl⟩ := onto x
  exact congrArg forget ((D n).absent c y h)

theorem arrow {c : Palette n} {x : X n} (h : (star x).has c) :
    Opp (star x) c (star (turn c x)) := by
  obtain ⟨y,rfl⟩ := onto x
  exact ((D n).neighbor c y h).2.2

theorem active {c : Palette n} {x : X n} : turn c x ≠ x ↔ (star x).has c := by
  refine ⟨fun h => by_contra fun e => h (absent e),fun h e => ?_⟩
  have ho := arrow h
  rw [e] at ho
  exact ho.elim (fun a => (star x).unique a.2 a.1) (fun a => (star x).unique a.1 a.2)

theorem linked (x : X n) (c : Palette n) :
    c ∈ (star x).out ↔ c ∈ (star (turn c x)).inc := by
  constructor
  · intro h
    exact ((arrow (x := x) (c := c) (.inr h)).resolve_right
      (fun e => (star x).unique e.1 h)).2
  · intro h
    have he := arrow (x := turn c x) (c := c) (.inl h)
    rw [invol c x] at he
    exact (he.resolve_left (fun e => (star _).unique h e.1)).2

theorem linked' (x : X n) (c : Palette n) :
    c ∈ (star x).inc ↔ c ∈ (star (turn c x)).out := by
  rw [linked,invol c x]

theorem continuous_observe : Continuous (observe (n := n)) :=
  continuous_pi fun w => ((continuous_apply w).comp continuous_subtypeVal).fst.fst

theorem continuous_forget : Continuous (forget (n := n)) :=
  continuous_observe.subtype_mk _

instance : CompactSpace (X n) := isCompact_iff_compactSpace.mp (isCompact_range continuous_observe)

instance : TopologicalSpace.MetrizableSpace (X n) :=
  TopologicalSpace.MetrizableSpace.subtype _

instance : ZeroDimensionalSpace (X n) :=
  inferInstanceAs (ZeroDimensionalSpace {x : List (Palette n) → Star n // x ∈ range observe})

theorem continuous_turn (c : Palette n) : Continuous (turn c) :=
  by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro w
    exact (continuous_apply (w ++ [c])).comp
      (show Continuous (fun z : X n => z.val) from continuous_subtypeVal)

theorem local_star : IsLocallyConstant (star (n := n)) :=
  (IsLocallyConstant.iff_continuous _).mpr ((continuous_apply []).comp
    (show Continuous (fun z : X n => z.val) from continuous_subtypeVal))

theorem all_stars [NeZero n] (s : Star n) : ∃ x : X n, star x = s := by
  obtain ⟨a,ha,hs⟩ := (D n).exists_labels (extend n) (s,false)
  exact ⟨forget ((D n).assemble ha (fun _ => false)),congrArg Prod.fst hs⟩

instance [NeZero n] : Nonempty (X n) := by
  obtain ⟨s,_⟩ := (endpoints (0 : Palette n)).1
  exact ⟨(all_stars s).choose⟩

def generator (c : Palette n) := step n c.succ

private def rep (c : Palette n) : Factor →* Equiv.Perm (X n) where
  toFun a := if a = 1 then 1 else ⟨turn c,turn c,invol c,invol c⟩
  map_one' := by simp
  map_mul' a b := by
    have cases2 : ∀ u : Factor, u = 1 ∨ u = gen := by decide
    have h : gen * gen = 1 := by decide
    have he : gen ≠ 1 := by decide
    rcases cases2 a with rfl | rfl <;> rcases cases2 b with rfl | rfl <;> simp [h,he]
    ext x : 1
    exact (invol c x).symm

instance : MulAction (Γ n) (X n) :=
  MulAction.compHom (X n) (Monoid.CoprodI.lift (rep (n := n)))

@[simp] theorem generator_turn (c : Palette n) (x : X n) : generator c • x = turn c x := by
  change (Monoid.CoprodI.lift rep (generator c)) x = _
  simp [generator, step, Monoid.CoprodI.lift_of,rep,show gen ≠ 1 by decide]
  rfl

theorem as_word (g : Γ n) : ∃ w : List (Palette n), (w.map generator).prod = g := by
  obtain ⟨l,rfl⟩ := step_generates n g
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons i l ih =>
    obtain ⟨w,hw⟩ := ih
    induction i using Fin.cases with
    | zero => exact ⟨w,by simp [step] at hw ⊢; exact hw⟩
    | succ c => exact ⟨c::w,by simp only [List.map_cons,List.prod_cons,hw]; rfl⟩

theorem smul_word (w : List (Palette n)) (x : X n) :
    (w.map generator).prod • x = walk turn w x := by
  induction w with
  | nil => simp [walk]
  | cons c w ih => simp only [List.map_cons,List.prod_cons,mul_smul,ih,generator_turn]; rfl

instance : ContinuousConstSMul (Γ n) (X n) where
  continuous_const_smul g := by
    obtain ⟨w,rfl⟩ := as_word g
    induction w with
    | nil => simp only [List.map_nil,List.prod_nil,one_smul]; exact continuous_id
    | cons c w ih =>
      simp only [List.map_cons,List.prod_cons,mul_smul,generator_turn]
      exact (continuous_turn c).comp ih

end Paper7.TreeGame
