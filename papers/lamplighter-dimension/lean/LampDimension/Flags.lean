import LampDimension.Grid

/-! # §5.1. The grid has a simplex carrying every color -/
namespace LampDimension.Cube
open scoped Classical
noncomputable section

/-- Vanishing on every list with one entry removed. -/
theorem faces_none {α : Type*} (f : List α → K) (xs : List α)
    (h : ∀ a t, xs.Perm (a::t) → f t = 0) : faces f xs = 0 := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    rw [faces,h x xs (.refl _),zero_add]
    exact ih _ fun a t e => h a (x::t) ((e.cons x).trans (.swap a x t))

/-- The sum over the facets does not depend on the order of the vertices. -/
theorem faces_perm {α : Type*} {xs ys : List α} (h : xs.Perm ys) (f : List α → K)
    (hf : ∀ a b, a.Perm b → f a = f b) : faces f xs = faces f ys := by
  induction h generalizing f with
  | nil => rfl
  | cons x h ih =>
    rw [faces,faces,hf _ _ h,ih _ fun a b e => hf _ _ (e.cons x)]
  | swap x y l =>
    simp only [faces]
    rw [show (fun ys => f (y::x::ys)) = fun ys => f (x::y::ys) from
      funext fun ys => hf _ _ (.swap x y ys)]
    abel
  | trans _ _ ih jh => exact (ih f hf).trans (jh f hf)

/-- The labels are exactly 0, ..., n-1, each once. -/
def once (n : ℕ) (l : List ℕ) : K := if l.Perm (List.range n) then 1 else 0

theorem once_perm (n : ℕ) (a b : List ℕ) (h : a.Perm b) : once n a = once n b :=
  if_congr ⟨h.symm.trans,h.trans⟩ rfl rfl

theorem once_missing {n i : ℕ} {l : List ℕ} (hi : i < n) (h : i ∉ l) : once n l = 0 :=
  ite_eq_right fun e => h (e.mem_iff.mpr (List.mem_range.mpr hi))

/-- Count the facets carrying exactly 0, ..., n-1. A list with all the labels
0, ..., n contributes one. If n is missing and the other labels are present,
one label is repeated and contributes two facets. All others contribute zero. -/
theorem count_facets (n : ℕ) (l : List ℕ) (le : ∀ x ∈ l, x ≤ n) :
    faces (once n) l = once (n+1) l := by
  by_cases h : n ∈ l
  · have e := List.perm_cons_erase h
    rw [faces_perm e _ (once_perm n),faces,
      show (fun ys => once n (n::ys)) = fun _ => 0 from funext fun ys => ite_eq_right
        fun e => (List.mem_range.mp (e.mem_iff.mp List.mem_cons_self)).false,
      faces_zero,add_zero,once_perm (n+1) _ _ e]
    have r : (List.range (n+1)).Perm (n::List.range n) := by
      rw [List.range_succ]
      exact List.perm_append_singleton _ _
    exact if_congr ⟨fun t => (t.cons n).trans r.symm,fun t => (t.trans r).cons_inv⟩ rfl rfl
  rw [once_missing (Nat.lt_succ_self n) h]
  by_cases some : ∃ a t, l.Perm (a::t) ∧ t.Perm (List.range n)
  · obtain ⟨a,t,e,ht⟩ := some
    have al : a ∈ l := e.mem_iff.mpr List.mem_cons_self
    have lt : a < n := lt_of_le_of_ne (le a al) fun eq => h (eq ▸ al)
    have r := List.perm_cons_erase (ht.mem_iff.mpr (List.mem_range.mpr lt))
    rw [faces_perm (e.trans (r.cons a)) _ (once_perm n),faces,faces,
      show (fun ys => once n (a::a::ys)) = fun _ => 0 from funext fun ys => ite_eq_right
        fun e => by simpa using e.nodup_iff.mpr List.nodup_range,
      faces_zero,add_zero,twice]
  exact faces_none _ _ fun a t e => ite_eq_right fun q => some ⟨a,t,e,q⟩

/-- A simplex on which c takes the values 0, ..., n-1, each once. -/
def full (c : V → ℕ) (n : ℕ) (xs : List V) : K := once n (xs.map c)

theorem full_map (c : V → ℕ) (u : V → V) (n : ℕ) (xs : List V) :
    full c n (xs.map u) = full (fun x => c (u x)) n xs := by
  unfold full
  rw [List.map_map]
  rfl

theorem full_missing (c : V → ℕ) (n : ℕ) (xs : List V) (i : ℕ) (hi : i < n)
    (miss : ∀ x ∈ xs, c x ≠ i) : full c n xs = 0 :=
  once_missing hi fun h => by
    obtain ⟨x,hx,e⟩ := List.mem_map.mp h
    exact miss x hx e

theorem full_facets (c : V → ℕ) (n : ℕ) (le : ∀ x, c x ≤ n) :
    full c (n+1) = faces (full c n) := by
  funext xs
  have e : faces (full c n) xs = faces (once n) (xs.map c) := faces_map c (once n) xs
  rw [e,count_facets n _ (by simpa using fun x _ => le x)]
  rfl

structure Marking (h n : ℕ) (c : V → ℕ) : Prop where
  bound : ∀ x, c x ≤ n
  low : ∀ i < n, ∀ x, x i = 0 → c x ≠ 0
  high : ∀ i < n, ∀ x, x i = h → c x ≠ i+1

/-- An odd number of grid simplices carry all the labels. On the top side the
last label is absent. The restriction is exactly the problem in one lower dimension. -/
theorem parity {h n : ℕ} {c : V → ℕ} (mark : Marking h n c) :
    grid h n (full c (n+1)) = 1 := by
  induction n generalizing c with
  | zero =>
    have z : c (fun _ => 0) = 0 := Nat.eq_zero_of_le_zero (mark.bound _)
    simp [grid,full,once,z]
  | succ n ih =>
    have sides : onSides h n (full c (n+1)) := by
      intro i hi t ht xs hx
      rcases ht with rfl|rfl
      · exact full_missing c _ xs 0 (by omega) (fun x e => mark.low i (by omega) x (hx x e))
      exact full_missing c _ xs (i+1) (by omega) (fun x e =>
        mark.high i (by omega) x (hx x e))
    have bottom (xs : List V) (hx : ∀ x ∈ xs, x n = 0) : full c (n+1) xs = 0 :=
      full_missing c _ xs 0 (by omega) (fun x e => mark.low n (by omega) x (hx x e))
    let a := fun x => c (put n h x)
    have next : Marking h n a := by
      constructor
      · intro x
        exact Nat.le_of_lt_succ (lt_of_le_of_ne (mark.bound _)
          (mark.high n (by omega) _ (by simp [put])))
      · intro i hi x e
        exact mark.low i (by omega) _ (by simpa [put,hi.ne] using e)
      intro i hi x e
      exact mark.high i (by omega) _ (by simpa [put,hi.ne] using e)
    rw [full_facets c (n+1) mark.bound,top_boundary h n _ sides bottom]
    simp_rw [full_map]
    exact ih next

end
end LampDimension.Cube
