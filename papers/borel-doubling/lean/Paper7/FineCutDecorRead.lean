import Paper7.FineCutDecor

/-! # Paper 7 §11.1. Reading an array from decorated stars

All generators turn across an edge, including those carrying no arrows.
Use the rank bijection on (symbol, index) and then erase the index.
The auxiliary parity and free bit of Paper 2 are erased before reading.
-/

noncomputable section
open Paper7.Threshold Paper2.Rooted Function Set
open Paper7.Arrays.Example (Γ Alphabet Factor gen step step_mul_self step_generates)
open Paper2.Marks (walk walk_append)
open Paper7.Ranks
open Paper7.Arrays.Example (T)
open Paper2.EdgeGame
namespace Paper7.TreeGame.Fine.Decor

variable {n : ℕ}

def observe (x : (rules n).Tree) (w : List (Palette n)) := (x.val w).1.1
abbrev Z (n : ℕ) := ↥(range (observe (n := n)))
def forget (x : (rules n).Tree) : Z n := ⟨observe x,mem_range_self _⟩

theorem onto : Surjective (forget (n := n)) := by
  rintro ⟨_,x,rfl⟩
  exact ⟨x,rfl⟩

def star (x : Z n) : Label n := x.val []

def turn (c : Palette n) (x : Z n) : Z n :=
  ⟨fun w => x.val (w ++ [c]),by
    obtain ⟨y,rfl⟩ := onto x
    exact ⟨(rules n).turn c y,rfl⟩⟩

@[simp] theorem turn_forget (c : Palette n) (x : (rules n).Tree) :
    turn c (forget x) = forget ((rules n).turn c x) := rfl

theorem invol (c : Palette n) : Involutive (turn c) := by
  intro x
  obtain ⟨y,rfl⟩ := onto x
  simp only [turn_forget, (rules n).invol c y]

theorem arrow (x : Z n) (c : Palette n) : Opp (star x) c (star (turn c x)) := by
  obtain ⟨y,rfl⟩ := onto x
  exact ((rules n).neighbor c y trivial).2.2

theorem continuous_observe : Continuous (observe (n := n)) :=
  continuous_pi fun w => ((continuous_apply w).comp continuous_subtypeVal).fst.fst

theorem continuous_forget : Continuous (forget (n := n)) :=
  continuous_observe.subtype_mk _

theorem continuous_turn (c : Palette n) : Continuous (turn c) :=
  by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro w
    exact (continuous_apply (w ++ [c])).comp
      (show Continuous (fun z : Z n => z.val) from continuous_subtypeVal)

theorem local_star : IsLocallyConstant (star (n := n)) :=
  (IsLocallyConstant.iff_continuous _).mpr ((continuous_apply []).comp
    (show Continuous (fun z : Z n => z.val) from continuous_subtypeVal))

private def rep (c : Palette n) : Factor →* Equiv.Perm (Z n) where
  toFun a := if a = 1 then 1 else ⟨turn c,turn c,invol c,invol c⟩
  map_one' := by simp
  map_mul' a b := by
    have cases2 : ∀ u : Factor, u = 1 ∨ u = gen := by decide
    have h : gen * gen = 1 := by decide
    have he : gen ≠ 1 := by decide
    rcases cases2 a with rfl | rfl <;> rcases cases2 b with rfl | rfl <;> simp [h,he]
    ext x : 1
    exact (invol c x).symm

instance : MulAction (Γ n) (Z n) :=
  MulAction.compHom (Z n) (Monoid.CoprodI.lift (rep (n := n)))

@[simp] theorem generator_turn (c : Palette n) (x : Z n) : generator c • x = turn c x := by
  change (Monoid.CoprodI.lift rep (generator c)) x = _
  simp [generator, step, Monoid.CoprodI.lift_of,rep,show gen ≠ 1 by decide]
  rfl

instance : ContinuousConstSMul (Γ n) (Z n) where
  continuous_const_smul g := by
    obtain ⟨w,rfl⟩ := as_word g
    induction w with
    | nil => simp only [List.map_nil,List.prod_nil,one_smul]; exact continuous_id
    | cons c w ih =>
      simp only [List.map_cons,List.prod_cons,mul_smul,generator_turn]
      exact (continuous_turn c).comp ih

theorem forget_eq (x y : (rules n).Tree)
    (h : ∀ w, Path (rules n).turn x w → Path (rules n).turn y w → observe x w = observe y w) :
    forget x = forget y := by
  have reduce (w : List (Palette n)) :
      ∃ v, Path (rules n).turn x v ∧ Path (rules n).turn y v ∧
        walk (rules n).turn w x = walk (rules n).turn v x ∧ walk (rules n).turn w y = walk (rules n).turn v y := by
    induction w with
    | nil => exact ⟨[],⟨trivial,by simp⟩,⟨trivial,by simp⟩,rfl,rfl⟩
    | cons i w ih =>
      obtain ⟨v,hv,hu,hx,hy⟩ := ih
      change ∃ z, _ ∧ _ ∧ (rules n).turn i (walk (rules n).turn w x) = _ ∧
        (rules n).turn i (walk (rules n).turn w y) = _
      rw [hx,hy]
      have hi : walk (rules n).turn v x ∈ (rules n).present i := trivial
      have hj : walk (rules n).turn v y ∈ (rules n).present i := trivial
      by_cases hr : v.head? = some i
      · cases v with
        | nil => simp at hr
        | cons j v =>
          obtain rfl : j = i := Option.some.inj hr
          exact ⟨v,⟨hv.1.1,hv.2.tail⟩,⟨hu.1.1,hu.2.tail⟩,(rules n).invol j _,(rules n).invol j _⟩
      · have hc : (i::v).IsChain (· ≠ ·) :=
          List.isChain_cons.mpr ⟨fun j hj e => hr (e.symm ▸ hj),hv.2⟩
        exact ⟨i::v,⟨⟨hv.1,((rules n).turn_ne_iff _ _).mpr hi⟩,hc⟩,
          ⟨⟨hu.1,((rules n).turn_ne_iff _ _).mpr hj⟩,hc⟩,rfl,rfl⟩
  apply Subtype.ext
  funext w
  obtain ⟨v,hv,hu,hx,hy⟩ := reduce w
  change ((x.val w).1).1 = ((y.val w).1).1
  rw [← (rules n).star_at,← (rules n).star_at,hx,hy,(rules n).star_at,(rules n).star_at]
  exact h v hv hu

def src (x : Z n) := (star x).src
def dst (x : Z n) := (star x).dst
def stepOf (a : Slot n) := step n a.1

theorem link (x : Z n) (a : Slot n) :
    a ∈ range (src x) ↔ a ∈ range (dst (stepOf a • x)) := by
  obtain ⟨i,j⟩ := a
  induction i using Fin.cases with
  | zero =>
    have h : stepOf ((0 : Alphabet n),j) = 1 := rfl
    rw [h,one_smul]
    exact (star x).loops j
  | succ i =>
    change _ ↔ _ ∈ range (dst (generator i • x))
    rw [generator_turn]
    exact (arrow x i).1 j

def code : Code (Alphabet n) (Z n) n (n+1) := fun p =>
  ((src p.1 p.2).1,(rule stepOf src dst link p).2)

theorem local_code : IsLocallyConstant (code (n := n)) :=
  (local_rule stepOf src dst link (local_star.comp Label.src)
    (local_star.comp Label.dst)).comp fun p => (p.1.1,p.2)

theorem bijective : Bijective (dispatch (Arrays.actionCode (step n) code)) :=
  rank_bijection stepOf src dst link

def array : Z n → T n := Arrays.record (step n) code bijective

theorem continuous_array : Continuous (array (n := n)) :=
  Arrays.continuous_record _ _ _ local_code

theorem array_turn (i : Palette n) (x : Z n) :
    array (turn i x) = Array.shift i (array x) := by
  rw [← generator_turn]
  exact Arrays.equivariant _ _ _ _ _

theorem read_tag (x : Z n) (j : Fin n) : ((array x).val 1 j).1 = (src x j).1 := by
  change (src ((1 : Γ n)⁻¹ • x) j).1 = _
  simp

variable [NeZero n]

theorem simple (x : Z n) (i : Palette n) (h : In (star x) i) :
    Array.changeAt i (array x) = -1 := by
  have z : Array.count i (array (turn i x)) = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro j hj
    have e := (Finset.mem_filter.mp hj).2
    rw [read_tag] at e
    exact h.2 _ (((arrow x i).2 _).mpr ⟨j,Prod.ext e rfl⟩)
  have one : Array.count i (array x) = 1 := by
    obtain ⟨j,hj⟩ := (h.1 0).mpr rfl
    apply Finset.card_eq_one.mpr
    refine ⟨j,?_⟩
    ext k
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,read_tag,Finset.mem_singleton]
    constructor
    · intro e
      have hz := (h.1 (src x k).2).mp ⟨k,Prod.ext e rfl⟩
      exact (src x).injective ((Prod.ext e hz.symm).trans hj.symm)
    · rintro rfl
      exact congrArg Prod.fst hj
  rw [Array.changeAt,← array_turn,one,z,ite_eq_left (by exact ⟨rfl,rfl⟩)]

def head (c : Palette n) (a b : Play ℕ) : Z n :=
  forget ((kinds n).origin (extend n) c true (a,b))

theorem measurable_head (c : Palette n) : Measurable (uncurry (head c)) := by
  have hf : Measurable (forget (n := n)) := continuous_forget.measurable
  exact hf.comp (((rules n).continuous_turn c).measurable.comp
    (((kinds n).rounds (extend n)).measurable_tree c))

theorem head_in (c : Palette n) (a b : Play ℕ) : In (star (head c a b)) c := by
  have h : Path (rules n).turn ((kinds n).origin (extend n) c true (a,b)) [] :=
    ⟨trivial,by simp⟩
  unfold head star forget
  change In ((((kinds n).origin (extend n) c true (a,b)).val []).1.1) c
  rw [(kinds n).half_eval (extend n) _ _ _ _ (by simp) h]
  exact ((kinds n).half_root (extend n) c true _).1

end Paper7.TreeGame.Fine.Decor
