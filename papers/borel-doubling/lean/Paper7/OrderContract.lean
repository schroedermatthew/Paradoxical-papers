import Paper7.OrderCut

/-!
# Paper 7, §8.4. Contracting a finite Borel partition

Use a copy of the contracted forest at each position in the input rows. A
parent move first swaps the current position with the maximizing position,
then takes the original parent step, then swaps the arrival position with
the original position. Thus every move label still acts by a Borel bijection.
The selected parent preserves position. Its rank, the maximum over its row,
strictly increases. Only the copy at position zero is needed for concatenation.
-/

noncomputable section
open Classical Function
namespace Paper7.Ordering
open Pairing

variable {I X : Type*} {R : X → X → Prop} {n m d k : ℕ}

theorem Steps.scaled {x y : X} (h : Steps (Steps R d) n x y) :
    Steps R (n*d) x y := by
  induction h with
  | stay => simpa using (Steps.stay (R := R) _)
  | edge h => simpa using h
  | rev _ ih => exact ih.rev
  | join _ _ h a b => exact a.join b (by simpa [Nat.add_mul] using Nat.mul_le_mul_right d h)

variable [MeasurableSpace X]

namespace Contract

variable (L : Rows X k) (F : Forest I X)

def best (hk : 0 < k) (v : Fin k → ℕ) : Fin k :=
  (Finset.exists_max_image Finset.univ v ⟨⟨0,hk⟩,Finset.mem_univ _⟩).choose

def winner (hk : 0 < k) (x : X) : Fin k := best hk (fun i => F.rank (L.row x i))

def leader (hk : 0 < k) (x : X) := L.row x (winner L F hk x)

theorem maximal (hk : 0 < k) (x : X) (i : Fin k) :
    F.rank (L.row x i) ≤ F.rank (leader L F hk x) :=
  (Finset.exists_max_image Finset.univ (fun j => F.rank (L.row x j))
    ⟨⟨0,hk⟩,Finset.mem_univ _⟩).choose_spec.2 _ (Finset.mem_univ i)

theorem winner_borel (hk : 0 < k) (hr : BorelChoice F.rank) :
    BorelChoice (winner L F hk) :=
  (borel_table (fun x i => F.rank (L.row x i)) (fun i => hr.pre (L.entry i))).comp (best hk)

theorem leader_borel (hk : 0 < k) (hr : BorelChoice F.rank) :
    Measurable (leader L F hk) :=
  measurable_switch (winner_borel L F hk hr) (fun i x => L.row x i) L.entry

abbrev Label (k : ℕ) (I : Type*) := Fin k × Fin k × I × Fin k

def jump (u : Label k I) : X ≃ X :=
  ((L.permute (Equiv.swap u.1 u.2.1)).toEquiv.trans (F.g u.2.2.1)).trans
    (L.permute (Equiv.swap u.2.2.2 u.1)).toEquiv

def choose (hk : 0 < k) (x : X) : Label k I :=
  (L.pos x,winner L F hk x,F.a (leader L F hk x),L.pos (F.up (leader L F hk x)))

theorem jump_eq (hk : 0 < k) (x : X) :
    jump L F (choose L F hk x) x =
      L.row (F.up (leader L F hk x)) (L.pos x) := by
  have eval (p : Equiv.Perm (Fin k)) (t : X) :
      (L.permute p).toEquiv t = L.row t (p (L.pos t)) := rfl
  simp only [choose,jump,Equiv.trans_apply,eval,Equiv.swap_apply_left,
    Forest.up,parent,leader]

theorem rise (hk : 0 < k) (x : X) :
    F.rank (leader L F hk x) <
      F.rank (leader L F hk (parent (jump L F) (choose L F hk) x)) := by
  let y := F.up (leader L F hk x)
  have h : parent (jump L F) (choose L F hk) x = L.row y (L.pos x) := jump_eq L F hk x
  rw [h]
  have bound := maximal L F hk (L.row y (L.pos x)) (L.pos y)
  rw [L.same,L.self] at bound
  exact (F.rise _).trans_le bound

variable [Fintype I]

def forest (hk : 0 < k) (hr : BorelChoice F.rank) : Forest (Label k I) X where
  g := jump L F
  a := choose L F hk
  rank := F.rank ∘ leader L F hk
  rise := rise L F hk
  move u := (L.permute (Equiv.swap u.2.2.2 u.1)).measurable.comp
    ((F.move _).comp (L.permute (Equiv.swap u.1 u.2.1)).measurable)
  back u := (L.permute (Equiv.swap u.1 u.2.1)).symm.measurable.comp
    ((F.back _).comp (L.permute (Equiv.swap u.2.2.2 u.1)).symm.measurable)
  label := by
    have hl := leader_borel L F hk hr
    exact L.index.prod ((winner_borel L F hk hr).prod
      ((F.label.pre hl).prod (L.index.pre (F.up_measurable.comp hl))))

omit [Fintype I] in
theorem jump_bound (hd : Diameter R d L) (hg : ∀ i x, Steps R 1 x (F.g i x))
    (u : Label k I) (x : X) : Steps R (d+1+d) x (jump L F u x) := by
  have perm (p : Equiv.Perm (Fin k)) (y : X) : Steps R d y (L.permute p y) := by
    have h := hd y (L.pos y) (p (L.pos y))
    rw [L.self] at h
    exact h
  exact ((perm (Equiv.swap u.1 u.2.1) x).join (hg u.2.2.1 _) le_rfl).join
    (perm (Equiv.swap u.2.2.2 u.1) _) le_rfl

/-- A bounded division may be enlarged by any prescribed factor m ≥ 2.
The old rows are recovered exactly by cutting the new rows into k-blocks. -/
theorem enlarge (hk : 0 < k) (hm : 2 ≤ m) (hr : BorelChoice F.rank)
    (hd : Diameter R d L) (hg : ∀ i x, Steps R 1 x (F.g i x)) :
    ∃ M : Rows X (m*k), M.cut hk (dvd_mul_left k m) = L ∧
      Diameter R (d + 2*(m-1)*(d+1+d) + d) M := by
  let H := forest L F hk hr
  have fixed (x) : L.pos (H.up x) = L.pos x := by
    change L.pos (jump L F (choose L F hk x) x) = _
    rw [jump_eq,L.position]
  obtain ⟨P,hp,hpos⟩ := H.division_preserves (R := Steps R (d+1+d))
    (fun u x => Steps.edge (jump_bound L F hd hg u x)) hm L.pos fixed
  let z : Fin k := ⟨0,hk⟩
  exact ⟨L.concat P z hpos,L.cut_concat P z hpos hk,
    L.concat_diameter P z hpos hd (fun x i j => (hp x i j).scaled)⟩

end Contract
end Paper7.Ordering
