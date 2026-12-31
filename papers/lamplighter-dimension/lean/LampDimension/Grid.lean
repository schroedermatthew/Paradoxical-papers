import LampDimension.Faces

/-! # §5.1. The triangulated integer grid and cancellation of interior faces -/
namespace LampDimension.Cube
open scoped Classical
noncomputable section

abbrev V := ℕ → ℕ

def put (i t : ℕ) (x : V) : V := Function.update x i t

def strip (i : ℕ) : ℕ → List V → (List V → K) → K
  | 0, _, _ => 0
  | h+1, xs, f => prism (put i h) (put i (h+1)) xs f + strip i h xs f

def grid (h : ℕ) : ℕ → (List V → K) → K
  | 0, f => f [fun _ => 0]
  | n+1, f => grid h n (fun xs => strip n h xs f)

theorem strip_add (i h : ℕ) (xs : List V) (f g : List V → K) :
    strip i h xs (fun ys => f ys + g ys) = strip i h xs f + strip i h xs g := by
  induction h with
  | zero => simp [strip]
  | succ h ih => rw [strip,prism_add,ih,strip,strip]; abel

theorem grid_add (h n : ℕ) (f g : List V → K) :
    grid h n (fun ys => f ys + g ys) = grid h n f + grid h n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [grid,grid,grid]
    simp_rw [strip_add]
    exact ih _ _

theorem grid_zero (h n : ℕ) : grid h n (fun _ => 0) = 0 := by
  have a := grid_add h n (fun _ => 0) (fun _ => 0)
  simp only [add_zero] at a
  exact a.trans (twice _)

theorem faces_zero {α : Type*} (xs : List α) : faces (fun _ => 0) xs = 0 := by
  induction xs <;> simp [faces, *]

theorem strip_boundary (i h : ℕ) (xs : List V) (f : List V → K) :
    strip i h xs (faces f) =
    f (xs.map (put i h)) + f (xs.map (put i 0)) + faces (fun ys => strip i h ys f) xs := by
  induction h with
  | zero => simp only [strip,twice,faces_zero,add_zero]
  | succ h ih =>
    rw [strip,prism_boundary,ih]
    simp only [strip,faces_add]
    have cancel (a b c d e : K) : a+b+c+(b+d+e)=a+d+(c+e) := by
      rw [show a+b+c+(b+d+e) = a+d+(c+e)+(b+b) by abel,twice,add_zero]
    exact cancel ..

theorem prism_zero {P : V → Prop} {u v : V → V} (hu : ∀ x, P x → P (u x))
    (hv : ∀ x, P x → P (v x)) (xs : List V) (inX : ∀ x ∈ xs, P x)
    (f : List V → K) (hf : ∀ ys, (∀ y ∈ ys, P y) → f ys = 0) :
    prism u v xs f = 0 := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    have h := inX x (by simp)
    have l (z) (hz : z ∈ xs) := inX z (by simp [hz])
    rw [prism,hf,zero_add]
    · refine ih l _ (fun ys hy => hf _ ?_)
      simp only [List.forall_mem_cons]
      exact ⟨hu x h,hy⟩
    · simp only [List.forall_mem_cons,List.forall_mem_map]
      exact ⟨hu x h,hv x h,fun z hz => hv z (l z hz)⟩

theorem strip_side (n h i t : ℕ) (lt : i < n) (xs : List V) (hx : ∀ x ∈ xs, x i = t)
    (f : List V → K) (hf : ∀ ys, (∀ y ∈ ys, y i = t) → f ys = 0) :
    strip n h xs f = 0 := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [strip,ih,add_zero]
    exact prism_zero (P := fun x => x i = t)
      (fun x a => by simpa [put,lt.ne] using a)
      (fun x a => by simpa [put,lt.ne] using a) xs hx f hf

def onSides (h n : ℕ) (f : List V → K) := ∀ i < n, ∀ t : ℕ, t = 0 ∨ t = h →
  ∀ xs : List V, (∀ x ∈ xs, x i = t) → f xs = 0

theorem strip_nil (n h : ℕ) (f : List V → K) : strip n h [] f = 0 := by
  induction h <;> simp [strip,prism, *]

/-- Only the top and bottom survive if the other sides carry no such simplex. -/
theorem stokes (h n : ℕ) (f : List V → K) (empty : f [] = 0) (sides : onSides h n f) :
    grid h n (faces f) = 0 := by
  induction n generalizing f with
  | zero => simp [grid,faces,empty]
  | succ n ih =>
    have stripSides : onSides h n (fun ys => strip n h ys f) := by
      intro i hi t ht xs hx
      exact strip_side n h i t hi xs hx f (sides i (by omega) t ht)
    have z (xs : List V) : strip n h xs (faces f) = faces (fun ys => strip n h ys f) xs := by
      have a (t) (ht : t = 0 ∨ t = h) : f (xs.map (put n t)) = 0 := by
        apply sides n (by omega) t ht
        simp [put]
      rw [strip_boundary,a _ (.inr rfl),a _ (.inl rfl),zero_add,zero_add]
    rw [grid]
    simp_rw [z]
    exact ih _ (strip_nil ..) stripSides

theorem top_boundary (h n : ℕ) (f : List V → K) (sides : onSides h n f)
    (bottom : ∀ xs, (∀ x ∈ xs, x n = 0) → f xs = 0) :
    grid h (n+1) (faces f) = grid h n (fun xs => f (xs.map (put n h))) := by
  have a : onSides h n (fun ys => strip n h ys f) := by
    intro i hi t ht xs hx
    exact strip_side n h i t hi xs hx f (sides i hi t ht)
  have b (xs : List V) : f (xs.map (put n 0)) = 0 := bottom _ (by simp [put])
  rw [grid]
  simp_rw [strip_boundary,b,add_zero]
  rw [grid_add,stokes h n _ (strip_nil ..) a,add_zero]

end
end LampDimension.Cube
