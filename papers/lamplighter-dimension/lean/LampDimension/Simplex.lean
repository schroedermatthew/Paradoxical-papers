import LampDimension.Flags

/-! # §5.1. Vertices in a single simplex differ by subset increments -/
namespace LampDimension.Cube
open scoped Classical
noncomputable section

def Link (n : ℕ) (x y : V) := ∀ i < n, x i ≤ y i ∧ y i ≤ x i + 1

theorem link_self (n : ℕ) (x : V) : Link n x x := fun _ _ => ⟨le_rfl,Nat.le_succ _⟩

theorem link_put {n : ℕ} {x y : V} (a : Link n x y) (k l : ℕ)
    (lo : k ≤ l) (hi : l ≤ k+1) : Link (n+1) (put n k x) (put n l y) := by
  intro i h
  rcases (Nat.lt_succ_iff.mp h).eq_or_lt with rfl|lt
  · simp [put,lo,hi]
  · simpa [put,lt.ne] using a i lt

theorem prism_witness (n k : ℕ) (xs : List V) (step : xs.Pairwise (Link n))
    (f : List V → K) (p : prism (put n k) (put n (k+1)) xs f ≠ 0) :
    ∃ ys, f ys ≠ 0 ∧ ys.Pairwise (Link (n+1)) ∧ ∀ y ∈ ys,
      ∃ x ∈ xs, y = put n k x ∨ y = put n (k+1) x := by
  induction xs generalizing f with
  | nil => exact (p rfl).elim
  | cons x xs ih =>
    obtain ⟨xs0,xs1⟩ := List.pairwise_cons.mp step
    rw [prism] at p
    by_cases a : f (put n k x :: put n (k+1) x :: xs.map (put n (k+1))) = 0
    · rw [a,zero_add] at p
      obtain ⟨ys,h,good,fromX⟩ := ih xs1 _ p
      refine ⟨put n k x::ys,h,List.pairwise_cons.mpr ⟨?_,good⟩,?_⟩
      · intro y hy
        obtain ⟨u,hu,rfl|rfl⟩ := fromX y hy
        · exact link_put (xs0 u hu) _ _ le_rfl (Nat.le_succ _)
        exact link_put (xs0 u hu) _ _ (Nat.le_succ _) le_rfl
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|l
        · exact ⟨x,List.mem_cons_self,Or.inl rfl⟩
        obtain ⟨u,hu,e⟩ := fromX y l
        exact ⟨u,List.mem_cons_of_mem x hu,e⟩
    · refine ⟨_,a,List.pairwise_cons.mpr ⟨?_,?_⟩,?_⟩
      · change ∀ y ∈ (x::xs).map (put n (k+1)), _
        intro y hy
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
        apply link_put _ k (k+1) (Nat.le_succ _) le_rfl
        rcases List.mem_cons.mp hu with rfl|l
        · exact link_self _ _ 
        exact xs0 u l
      · change ((x::xs).map (put n (k+1))).Pairwise (Link (n+1))
        apply List.pairwise_map.mpr
        exact step.imp fun h => link_put h _ _ le_rfl (Nat.le_succ _)
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|l
        · exact ⟨x,List.mem_cons_self,Or.inl rfl⟩
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (show y ∈ (x::xs).map (put n (k+1)) from l)
        exact ⟨u,hu,Or.inr rfl⟩

theorem grid_witness (h n : ℕ) (f : List V → K) (p : grid h n f ≠ 0) :
    ∃ xs, f xs ≠ 0 ∧ xs.Pairwise (Link n) := by
  induction n generalizing f with
  | zero => exact ⟨_,p,by simp⟩
  | succ n ih =>
    rw [grid] at p
    obtain ⟨xs,hx,a⟩ := ih _ p
    suffices b : ∀ k : ℕ, strip n k xs f ≠ 0 → ∃ ys, f ys ≠ 0 ∧ ys.Pairwise (Link (n+1)) from
      b h hx
    intro k
    induction k with
    | zero => exact fun u => (u rfl).elim
    | succ k e =>
      intro u
      rw [strip] at u
      by_cases l : strip n k xs f = 0
      · rw [l,add_zero] at u
        obtain ⟨ys,p',q,_⟩ := prism_witness n k xs a f u
        exact ⟨ys,p',q⟩
      exact e l

theorem comparable {xs : List V} {n : ℕ} (h : xs.Pairwise (Link n))
    {x y : V} (a : x ∈ xs) (b : y ∈ xs) : Link n x y ∨ Link n y x := by
  induction xs with
  | nil => simp at a
  | cons z xs ih =>
    obtain ⟨hz,hxs⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp a with rfl|hx
    · rcases List.mem_cons.mp b with rfl|hy
      · exact Or.inl (link_self _ _)
      exact Or.inl (hz _ hy)
    rcases List.mem_cons.mp b with rfl|hy
    · exact Or.inr (hz _ hx)
    exact ih hxs hx hy

/-- A fully labeled simplex in the triangulation of the integer cube. -/
theorem sperner {h n : ℕ} {c : V → ℕ} (mark : Marking h n c) :
    ∃ f : Fin (n+1) → V, (∀ i, c (f i) = i.val) ∧
      ∀ i j, Link n (f i) (f j) ∨ Link n (f j) (f i) := by
  obtain ⟨xs,full,good⟩ := grid_witness h n _ ((parity mark).trans_ne one_ne_zero)
  have hit (i : Fin (n+1)) : ∃ x ∈ xs, c x = i.val := by
    by_contra! bad
    exact full (full_missing c _ xs _ i.isLt bad)
  choose f mem val using hit
  exact ⟨f,val,fun i j => comparable good (mem i) (mem j)⟩

end
end LampDimension.Cube
