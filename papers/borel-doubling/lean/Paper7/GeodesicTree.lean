import Paper7.GeodesicBase

/-! # Paper 7 §15.1. The physical tree of reduced histories

Vertices retain the path from the root, even when two observations are
equal. Colors along a reduced live walk multiply without cancellation in
the free product of order-two groups. Thus between any physical endpoints
there is at most one reduced live walk, and it minimizes length.
-/

noncomputable section
open Function Set Classical Paper7.Threshold Paper2.Rooted Paper2.Marks
open Paper7.Arrays.Example (Γ Factor gen step step_mul_self)
namespace Paper7.TreeGame.Fine.Geodesic
variable {n : ℕ} {V : Type}

def Lift.Unique (L : Lift n V) : Prop :=
  ∀ (v : V) (u w : List (Palette n)), Path turn (L.atRoot v) u →
    Path turn (L.atRoot v) w → walk L.next u v = walk L.next w v → u = w

def Lift.Connected (L : Lift n V) : Prop :=
  ∀ v u : V, ∃ w : List (Palette n), walk L.next w v = u

theorem Lift.shortest {L : Lift n V} (h : L.Unique) (v : V) (u w : List (Palette n))
    (e : walk L.next u v = walk L.next w v) :
    (record (L.atRoot v) u).length ≤ w.length := by
  have eq := h v _ _ (record_path _ u) (record_path _ w) (by rw [L.preserve,L.preserve,e])
  rw [eq]
  exact record_length _ _

abbrev Vertex (x : X n) := {w : List (Palette n) // Path turn x w}

def origin (x : X n) : Vertex x := ⟨[],trivial,List.isChain_nil⟩

variable {x : X n}

def read (v : Vertex x) := walk turn v.val x

def go (i : Palette n) (v : Vertex x) : Vertex x :=
  if h : (star (read v)).has i then ⟨toggle i v.val,toggle_path v.property h⟩ else v

theorem go_type (i : Palette n) (v : Vertex x) : read (go i v) = turn i (read v) := by
  rw [go]
  split
  · exact toggle_walk _ invol _ _ _
  · rename_i h
    exact (absent h).symm

theorem go_back (i : Palette n) : Involutive (go (x := x) i) := by
  intro v
  by_cases h : (star (read v)).has i
  · have a : (star (read (go i v))).has i := by
      rw [go_type]
      exact (role_other h).1
    rw [go,dite_eq_left a]
    apply Subtype.ext
    change toggle i (go i v).val = v.val
    rw [go,dite_eq_left h]
    change toggle i (toggle i v.val) = v.val
    have hv := v.property.2
    cases e : v.val with
    | nil => simp [toggle]
    | cons j w =>
      by_cases he : j = i
      · subst j
        rw [e] at hv
        have ne : w.head? ≠ some i := fun z => (List.isChain_cons.mp hv).1 i z rfl
        simp [toggle,ne]
      · simp [toggle,he]
  · have e : go i v = v := by rw [go,dite_eq_right h]
    rw [e,e]

def tree (x : X n) : Lift n (Vertex x) where
  atRoot := read
  next := go
  back := go_back
  acts := go_type
  stay i v h := by rw [go,dite_eq_right h]

theorem tree_walk (x : X n) (w : List (Palette n)) :
    (walk (tree x).next w (origin x)).val = record x w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    let v := walk (tree x).next w (origin x)
    have e : read v = walk turn w x := map_walk (tree x).acts w (origin x)
    change (go i v).val = _
    rw [record,go]
    by_cases h : (star (read v)).has i
    · rw [dite_eq_left h,ite_eq_left (e ▸ h)]
      exact congrArg (toggle i) ih
    · rw [dite_eq_right h,ite_eq_right (e ▸ h)]
      exact ih

theorem tree_connected (x : X n) : (tree x).Connected := by
  have root (v : Vertex x) : walk (tree x).next v.val (origin x) = v :=
    Subtype.ext ((tree_walk _ _).trans (record_of_path v.property))
  intro v u
  have back : walk (tree x).next v.val.reverse v = origin x :=
    (congrArg (walk _ v.val.reverse) (root v).symm).trans
      (reverse_walk (tree x).back _ _)
  exact ⟨u.val ++ v.val.reverse,by rw [walk_append,back,root u]⟩

private def letters (w : List (Palette n)) (hw : w.IsChain (· ≠ ·)) :
    Monoid.CoprodI.Word (fun _ : Palette n => Factor) where
  toList := w.map fun i => ⟨i,gen⟩
  ne_one l hl := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
    exact (by decide : gen ≠ 1)
  chain_ne := (List.isChain_map _).mpr hw

private theorem letters_prod (w : List (Palette n)) (hw : w.IsChain (· ≠ ·)) :
    (letters w hw).prod = (w.map generator).prod := by
  simp only [Monoid.CoprodI.Word.prod,letters,List.map_map]
  rfl

theorem reduced_injective {u w : List (Palette n)} (hu : u.IsChain (· ≠ ·))
    (hw : w.IsChain (· ≠ ·)) (e : (u.map generator).prod = (w.map generator).prod) : u = w := by
  have eq : letters u hu = letters w hw :=
    Monoid.CoprodI.Word.equiv.symm.injective
      ((letters_prod _ hu).trans (e.trans (letters_prod _ hw).symm))
  have f := congrArg (fun a => a.toList.map Sigma.fst) eq
  simpa [letters,Function.comp_def] using f

def position (v : Vertex x) : Γ n := (v.val.map generator).prod

theorem position_step {i : Palette n} {v : Vertex x} (h : (star (read v)).has i) :
    position (go i v) = generator i * position v := by
  rw [go,dite_eq_left h]
  change ((toggle i v.val).map generator).prod = generator i * (v.val.map generator).prod
  rw [toggle]
  split
  · rename_i e
    cases f : v.val with
    | nil => simp [f] at e
    | cons j w =>
      rw [f] at e
      obtain rfl : j = i := Option.some.inj e
      rw [List.tail_cons,List.map_cons,List.prod_cons,← mul_assoc,
        show generator j * generator j = 1 from step_mul_self n j.succ,one_mul]
  · rfl

theorem position_walk (v : Vertex x) (w : List (Palette n)) (h : Live turn (read v) w) :
    position (walk (tree x).next w v) = (w.map generator).prod * position v := by
  induction w with
  | nil => simp [walk]
  | cons i w ih =>
    have e : read (walk (tree x).next w v) = walk turn w (read v) := map_walk (tree x).acts _ _
    have a : (star (read (walk (tree x).next w v))).has i := e.symm ▸ active.mp h.2
    change position (go i (walk (tree x).next w v)) = _
    rw [position_step a,ih h.1,List.map_cons,List.prod_cons,mul_assoc]

theorem tree_unique (x : X n) : (tree x).Unique := by
  intro v u w hu hw e
  have eq := congrArg position e
  rw [position_walk v u hu.1,position_walk v w hw.1] at eq
  exact reduced_injective hu.2 hw.2 (mul_right_cancel eq)

end Paper7.TreeGame.Fine.Geodesic
