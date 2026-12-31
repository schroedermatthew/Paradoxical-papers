import Paper6.Lifted

/-! # Unique lifts and projection of fixed paths (§4.3)

The sign on a generator specifies whether the lifted edge advances
or goes back a layer. These statements apply before any selection. -/

noncomputable section
namespace Paper6.Lift
open Paper5.Exterior Paper5.Grove

variable {Γ L : Type} [Group Γ] {m : ℕ} (d : Basis Γ m) (a : Equiv.Perm L)
local notation "W" => V Γ L

/-- A base incidence lifts uniquely at any given vertex. -/
theorem unique_incidence (v : W) (p : Letter m) :
    ∃! w, (∃ t, neighbor d a v t = w) ∧ w.pos = v.pos * d.step p := by
  refine ⟨neighbor d a v p,⟨⟨p,rfl⟩,rfl⟩,?_⟩
  rintro w ⟨⟨t,rfl⟩,e⟩
  have h : t = p := d.injective (mul_left_cancel (show v.pos * d.step t = _ from e))
  rw [h]

/-- Lift the first n steps from any prescribed layer. Any other lift
agrees up to and including the last vertex. -/
theorem path_lift (n : ℕ) (r : ℕ → Γ) (s : ℕ → Letter m)
    (step : ∀ j < n, r (j+1) = r j * d.step (s j)) (i : L) :
    ∃ w : ℕ → W, w 0 = V.mk (r 0) i ∧
      (∀ j ≤ n, (w j).pos = r j) ∧
      (∀ j < n, w (j+1) = neighbor d a (w j) (s j)) ∧
      ∀ u : ℕ → W, u 0 = V.mk (r 0) i → (∀ j ≤ n, (u j).pos = r j) →
        (∀ j < n, ∃ t, neighbor d a (u j) t = u (j+1)) → ∀ j ≤ n, u j = w j := by
  let w : ℕ → W := Nat.rec (V.mk (r 0) i) (fun j v => neighbor d a v (s j))
  have pos : ∀ j ≤ n, (w j).pos = r j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      change (w j).pos * d.step (s j) = _
      rw [ih (by omega),step j hj]
  refine ⟨w,rfl,pos,fun _ _ => rfl,?_⟩
  intro u init base walk j hj
  induction j with
  | zero => exact init
  | succ j ih =>
    have lift := unique_incidence d a (u j) (s j)
    apply lift.unique
    · exact ⟨walk j hj,by rw [base _ hj,base j (by omega),step j hj]⟩
    rw [ih (by omega)]
    exact ⟨⟨s j,rfl⟩,rfl⟩

theorem reverse_neighbor (v : W) (t : Letter m) :
    neighbor d a (neighbor d a v t) (rev t) = v := by
  rcases v with ⟨v,i⟩
  rcases t with ⟨j,_|_⟩ <;> simp [neighbor,rev]

/-- If a walk did not immediately reverse upstairs then it cannot
immediately reverse in the tree downstairs. -/
theorem project_no_reverse (u v w : W)
    (e : ∃ t, neighbor d a u t = v) (f : ∃ t, neighbor d a v t = w)
    (diff : u ≠ w) : u.pos ≠ w.pos := by
  obtain ⟨p,ep⟩ := e
  have back : neighbor d a v (rev p) = u := by rw [← ep,reverse_neighbor]
  intro eq
  have same : u.pos = v.pos * d.step (rev p) := congrArg V.pos back.symm
  exact diff ((unique_incidence d a v (rev p)).unique
    ⟨⟨_,back⟩,same⟩ ⟨f,eq.symm.trans same⟩)

/-- A hypothetical cycle yields a periodic walk without backtracking.
Its image in the fixed tree has a leaf, forcing a reversal. -/
theorem no_cycle (n : ℕ) (hn : 0 < n) (w : ℕ → W)
    (period : ∀ i, w (i+n) = w i)
    (step : ∀ i, ∃ t, neighbor d a (w i) t = w (i+1))
    (simple : ∀ i, w i ≠ w (i+2)) : False := by
  classical
  let U := (Finset.range n).image fun i => (w i).pos
  have mem (i : ℕ) : (w i).pos ∈ U := by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      rcases lt_or_ge i n with h|h
      · exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr h)
      rw [show w i = w (i-n) by simpa only [Nat.sub_add_cancel h] using period (i-n)]
      exact ih _ (by omega)
  obtain ⟨v,hv,leaf⟩ := d.leaf U ⟨_,mem 0⟩
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
  let i := j+n-1
  have mid : w (i+1) = w j := by rw [show i+1 = j+n by unfold i; omega,period]
  obtain ⟨p,ep⟩ := step i
  obtain ⟨q,eq⟩ := step (i+1)
  have inc : neighbor d a (w (i+1)) (rev p) = w i := by rw [← ep,reverse_neighbor]
  have e : (w j).pos * d.step (rev p) = (w i).pos := by
    rw [← mid]
    exact congrArg V.pos inc
  have f : (w j).pos * d.step q = (w (i+2)).pos := by
    rw [← mid]
    exact congrArg V.pos eq
  have same := leaf (rev p) q (e.symm ▸ mem i) (f.symm ▸ mem (i+2))
  apply project_no_reverse d a _ _ _ (step i) (step (i+1)) (simple i)
  rw [← e,← f,same]

end Paper6.Lift
