import Paper7.Opposite

/-! # Paper 7 §15.1. Erasing stays and immediate reversals

Words are read from the right. The stack of surviving colors is updated
only at a live step. The endpoint is preserved even before passing from a
physical vertex to its rooted type.
-/

noncomputable section
open Function Set Classical Paper7.Threshold Paper2.Rooted Paper2.Marks
namespace Paper7.TreeGame.Fine
namespace Geodesic

variable {n : ℕ} {V : Type}

/-- A realization by physical vertices. The coloring gives involutions
that act trivially at absent colors. -/
structure Lift (n : ℕ) (V : Type) where
  atRoot : V → X n
  next : Palette n → V → V
  back : ∀ i, Involutive (next i)
  acts : ∀ i v, atRoot (next i v) = turn i (atRoot v)
  stay : ∀ i v, ¬(star (atRoot v)).has i → next i v = v

def toggle (i : Palette n) (w : List (Palette n)) :=
  if w.head? = some i then w.tail else i :: w

theorem toggle_walk (τ : Palette n → V → V) (inv : ∀ i, Involutive (τ i))
    (i : Palette n) (w : List (Palette n)) (v : V) :
    walk τ (toggle i w) v = τ i (walk τ w v) := by
  unfold toggle
  split
  · rename_i eq
    cases w with
    | nil => simp at eq
    | cons j w =>
      obtain rfl : j = i := Option.some.inj eq
      exact (inv j _).symm
  · rfl

theorem toggle_path {i : Palette n} {w : List (Palette n)} {x : X n}
    (hw : Path turn x w) (hi : (star (walk turn w x)).has i) :
    Path turn x (toggle i w) := by
  unfold toggle
  split
  · rename_i eq
    cases w with
    | nil => simp at eq
    | cons j w => exact ⟨hw.1.1,hw.2.tail⟩
  · rename_i ne
    exact ⟨⟨hw.1,active.mpr hi⟩,
      List.isChain_cons.mpr ⟨fun _ h e => ne (e.symm ▸ h),hw.2⟩⟩

def record (x : X n) : List (Palette n) → List (Palette n)
  | [] => []
  | i :: w => if (star (walk turn w x)).has i then toggle i (record x w) else record x w

theorem record_length (x : X n) (w : List (Palette n)) :
    (record x w).length ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons i w ih =>
    rw [record,List.length_cons]
    unfold toggle
    split_ifs <;> first | omega | (simp only [List.length_tail,List.length_cons]; omega)

theorem record_walk (x : X n) (w : List (Palette n)) :
    walk turn (record x w) x = walk turn w x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change _ = turn i (walk turn w x)
    rw [record]
    split
    · rw [toggle_walk _ invol,ih]
    · rename_i h
      rw [ih,absent h]

theorem Lift.preserve (L : Lift n V) (v : V) (w : List (Palette n)) :
    walk L.next (record (L.atRoot v) w) v = walk L.next w v := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change _ = L.next i (walk L.next w v)
    rw [record]
    split
    · rw [toggle_walk _ L.back,ih]
    · rename_i h
      rw [ih,L.stay i _ (by rw [map_walk L.acts]; exact h)]

theorem record_path (x : X n) (w : List (Palette n)) :
    Path turn x (record x w) := by
  induction w with
  | nil => exact ⟨trivial,List.isChain_nil⟩
  | cons i w ih =>
    rw [record]
    split
    · rename_i hi
      exact toggle_path ih (by rwa [record_walk])
    · exact ih

theorem record_of_path {x : X n} {w : List (Palette n)} (hw : Path turn x w) :
    record x w = w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have h : w.head? ≠ some i := fun e => (List.isChain_cons.mp hw.2).1 i e rfl
    rw [record,ite_eq_left (active.mp hw.1.2),ih ⟨hw.1.1,hw.2.tail⟩,toggle,ite_eq_right h]

@[simp] theorem record_idem (x : X n) (w : List (Palette n)) :
    record x (record x w) = record x w := record_of_path (record_path _ _)

theorem borel (w u : List (Palette n)) : MeasurableSet {x : X n | record x w = u} := by
  induction w generalizing u with
  | nil => simp only [record]; exact MeasurableSet.const _
  | cons i w ih =>
    let A := {x : X n | (star (walk turn w x)).has i}
    have ma : MeasurableSet A := by
      have h : Continuous (walk turn w) := by
        simp_rw [show walk turn w = (fun x : X n => (w.map generator).prod • x) from
          funext fun x => (smul_word _ _).symm]
        exact continuous_const_smul _
      have e : A = {x : X n | turn i (walk turn w x) = walk turn w x}ᶜ :=
        Set.ext fun _ => active.symm
      rw [e]
      exact (isClosed_eq ((continuous_turn i).comp h) h).measurableSet.compl
    have eq : {x : X n | record x (i::w) = u} =
        (A ∩ ⋃ v : List (Palette n), {x | record x w = v} ∩ { _x | toggle i v = u}) ∪
        (Aᶜ ∩ {x | record x w = u}) := by
      ext x
      by_cases h : (star (walk turn w x)).has i <;> simp [A,record,h]
    rw [eq]
    exact (ma.inter (MeasurableSet.iUnion fun v =>
      (ih v).inter (MeasurableSet.const _))).union (ma.compl.inter (ih u))

end Geodesic
namespace Choice
open Geodesic
variable {n r : ℕ} {f : X n → X n} (s : Choice n r f)

/-- Shorten the given Borel routing, preserving its physical endpoints. -/
def shorten : Choice n r f where
  w x := ⟨record x (s.w x).val,(record_length _ _).trans (s.w x).property⟩
  borel a := by
    have eq : {x : X n | (⟨record x (s.w x).val,(record_length _ _).trans (s.w x).property⟩ :
        Word n r) = a} =
        ⋃ b : Word n r, {x | s.w x = b} ∩ {x | record x b.val = a.val} := by
      ext x
      simp [Subtype.ext_iff, (s.w x).property]
    rw [eq]
    exact MeasurableSet.iUnion fun b => (s.borel b).inter (Geodesic.borel _ _)
  move x := by
    rw [smul_word,record_walk,← smul_word,s.move]

end Choice
end Paper7.TreeGame.Fine
