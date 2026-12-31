import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Paper7.BarrierValues

/-!
# Paper 7 §§11.2 and 12.1. A uniform bound in the games

Here true means the interior endpoint is the head. All signed quantities
are measured toward the interior. Side games may be indexed by an infinite
set, and the simultaneous strategy is constructed by recursion on rounds.
-/

noncomputable section

open Paper2.EdgeGame Paper7.Threshold Classical

namespace Paper7.Barrier

abbrev PairPlay := Play ℕ × Play ℕ

/-- The player inside is trying to realize P. -/
def Inside (r : Bool) (P : PairPlay → Prop) : Prop :=
  if r then ∃ τ : Second ℕ, ∀ a, P (a,againstFirst τ a)
  else ∃ σ : First ℕ, ∀ b, P (againstSecond σ b,b)

/-- The exterior player is trying to realize P. -/
def Outside (r : Bool) (P : PairPlay → Prop) : Prop :=
  if r then ∃ σ : First ℕ, ∀ b, P (againstSecond σ b,b)
  else ∃ τ : Second ℕ, ∀ a, P (a,againstFirst τ a)

theorem Inside.mono {r : Bool} {P Q : PairPlay → Prop} (h : Inside r P)
    (e : ∀ z, P z → Q z) : Inside r Q := by
  cases r <;> simp only [Inside, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
    obtain ⟨s,hs⟩ := h <;> exact ⟨s,fun a => e _ (hs a)⟩

theorem determined (r : Bool) (P : PairPlay → Prop) (hm : MeasurableSet {z | P z}) :
    Inside r P ∨ Outside r (fun z => ¬P z) := by
  cases r
  · exact decide_hit (n := 0) (fun _ a b => P (a,b)) (fun _ => hm) 0
  · rcases decide_hit (n := 0) (fun _ a b => ¬P (a,b)) (fun _ => hm.compl) 0 with
      h | ⟨τ,hτ⟩
    · exact .inr h
    · exact .inl ⟨τ,fun a => not_not.mp (hτ a)⟩

def runAt {J : Type} (r : J → Bool) (v : View J ℕ) (u : Play (J → ℕ)) (j : J) :
    PairPlay :=
  if r j then (branch u j,center v u j) else (center v u j,branch u j)

/-- Mixed exterior strategies on any family of boundary edges. -/
theorem simultaneous_outside {J : Type} (r : J → Bool) (P : J → PairPlay → Prop)
    (h : ∀ j, Outside (r j) (P j)) (v : View J ℕ) :
    ∃ u, ∀ j, P j (runAt r v u j) := by
  have both (j : J) : ∃ (σ : First ℕ) (τ : Second ℕ),
      (r j = true → ∀ b, P j (againstSecond σ b,b)) ∧
      (r j = false → ∀ a, P j (a,againstFirst τ a)) := by
    have hj := h j
    unfold Outside at hj
    cases e : r j <;> rw [e] at hj
    · obtain ⟨τ,ht⟩ := hj
      exact ⟨fun _ _ => 0, τ, by simp [ht]⟩
    · obtain ⟨σ,hs⟩ := hj
      exact ⟨σ, fun _ _ => 0, by simp [hs]⟩
  choose σ τ hst using both
  let F := fun (t : ℕ) (prev : Fin t → J → ℕ) (j : J) =>
    if r j then σ j t (fun k => v j k.val (fun i => prev ⟨i.val,by omega⟩))
    else τ j t (fun k => v j k.val (fun i => prev ⟨i.val,by omega⟩))
  obtain ⟨u,hu⟩ := simultaneous F
  refine ⟨u,fun j => ?_⟩
  have hj (t) := congrFun (hu t) j
  unfold F at hj
  unfold runAt
  cases e : r j
  · have eq : branch u j = againstFirst (τ j) (center v u j) := by
      funext t
      exact (hj t).trans (ite_eq_right (by simp [e]))
    simp only [Bool.false_eq_true, ↓reduceIte,eq]
    exact (hst j).2 e _
  · have eq : branch u j = againstSecond (σ j) (center v u j) := by
      funext t
      exact (hj t).trans (ite_eq_left e)
    simp only [↓reduceIte,eq]
    exact (hst j).1 e _

variable {n : ℕ}

def inward (p : Score (Palette n) ℕ) (r : Bool) (c : Palette n) (z : PairPlay) : ℤ :=
  if r then p c z.1 z.2 else -p c z.1 z.2

theorem neutral_outside (p : Score (Palette n) ℕ)
    (opt : ∀ c, Lower p c 0 ∧ Upper p c 0) (r : Bool) (c : Palette n) :
    Outside r (fun z => 0 ≤ inward p r c z) := by
  cases r
  · obtain ⟨τ,hτ⟩ := (opt c).2
    exact ⟨τ,fun a => neg_nonneg.mpr (hτ a)⟩
  · exact (opt c).1

/-- At stage j the designated side edge is (j,none). The other q side
edges at that vertex have indices (j,some i). -/
abbrev RayPorts (q : ℕ) := ℕ × Option (Fin q)

abbrev Distance (n : ℕ) := Bool → Palette n → PairPlay → ℕ

/-- Geometric input for an infinite prescribed path. The balance relates
successive forward flow values and accounts for a nonnegative loss at each
vertex. The distance on a test edge grows by at most one per step. -/
structure Ray (p : Score (Palette n) ℕ) (d : Distance n) (r : Bool) (c : Palette n) where
  q : ℕ
  side : RayPorts q → Bool
  color : RayPorts q → Palette n
  role : ∀ j, side (j,none) = r
  tested : ∀ j, color (j,none) = c
  view : View (RayPorts q) ℕ
  realize : ∀ u, let z := runAt side view u
    ∃ (f : ℕ → ℤ) (B : ℤ) (D : ℕ),
      (∀ j, f j ≤ B) ∧
      (∀ j, f j + (∑ i, inward p (side (j,i)) (color (j,i)) (z (j,i))) ≤ f (j+1)) ∧
      ∀ j, d r c (z (j,none)) ≤ D+j

/-- Interior objective. Strictly outward flow needs no distance test. -/
def Goal (p : Score (Palette n) ℕ) (d : Distance n) (r : Bool) (c : Palette n)
    (k : ℕ) (z : PairPlay) : Prop :=
  inward p r c z < 0 ∨ (inward p r c z = 0 ∧ d r c z ≤ k)

theorem goal_measurable {p : Score (Palette n) ℕ} {d : Distance n}
    (hp : ∀ i, Measurable (Function.uncurry (p i))) (hd : ∀ s i, Measurable (d s i))
    (r : Bool) (c : Palette n) (k : ℕ) : MeasurableSet {z | Goal p d r c k z} := by
  have hi : Measurable (inward p r c) := by
    cases r
    · exact (hp c).neg
    · exact hp c
  exact (measurableSet_lt hi measurable_const).union
    ((measurableSet_eq_fun hi measurable_const).inter (measurableSet_le (hd r c) measurable_const))

/-- A bounded nondecreasing integer sequence must stop increasing. -/
theorem plateau (f : ℕ → ℤ) (B : ℤ) (hb : ∀ j, f j ≤ B)
    (mono : ∀ j, f j ≤ f (j+1)) : ∃ N, ∀ j ≥ N, f (j+1) = f j := by
  obtain ⟨_,⟨N,rfl⟩,hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ j, f j = z) ⟨B,by rintro _ ⟨j,rfl⟩; exact hb j⟩ ⟨_,0,rfl⟩
  refine ⟨N,fun j hj => le_antisymm ?_ (mono j)⟩
  exact (hmax _ ⟨j+1,rfl⟩).trans (monotone_nat_of_le_succ mono hj)

theorem force_distance {p : Score (Palette n) ℕ} {d : Distance n}
    (hp : ∀ i, Measurable (Function.uncurry (p i))) (hd : ∀ s i, Measurable (d s i))
    (opt : ∀ i, Lower p i 0 ∧ Upper p i 0)
    {r : Bool} {c : Palette n} (A : Ray p d r c) :
    ∃ k, Inside r (Goal p d r c k) := by
  by_contra! bad
  let P : RayPorts A.q → PairPlay → Prop := fun j z =>
    match j.2 with
    | none => ¬Goal p d r c (2*j.1) z
    | some _ => 0 ≤ inward p (A.side j) (A.color j) z
  have h (j : RayPorts A.q) : Outside (A.side j) (P j) := by
    obtain ⟨j,_|i⟩ := j
    · rw [A.role]
      exact (determined _ _ (goal_measurable hp hd r c (2*j))).resolve_left (bad _)
    · exact neutral_outside p opt _ _
  obtain ⟨u,hu⟩ := simultaneous_outside A.side P h A.view
  obtain ⟨f,B,D,hb,hf,hdist⟩ := A.realize u
  let z := runAt A.side A.view u
  let val := fun (j : ℕ) (i : Option (Fin A.q)) =>
    inward p (A.side (j,i)) (A.color (j,i)) (z (j,i))
  have deny (j : ℕ) : ¬Goal p d r c (2*j) (z (j,none)) := hu (j,none)
  have nonneg (j : ℕ) (i) : 0 ≤ val j i := by
    cases i with
    | none =>
      unfold val
      rw [A.role,A.tested]
      exact le_of_not_gt fun h => deny j (.inl h)
    | some i => exact hu (j,some i)
  have step (j) : f j + val j none ≤ f (j+1) := by
    have le : val j none ≤ ∑ i, val j i :=
      Finset.single_le_sum (fun i _ => nonneg j i) (Finset.mem_univ _)
    exact (add_le_add_right le _).trans (hf j)
  obtain ⟨N,hN⟩ := plateau f B hb fun j => (le_add_of_nonneg_right (nonneg j none)).trans (step j)
  let j := N+D
  have eq : val j none = 0 := by
    have := hN j (by unfold j; omega)
    have := nonneg j none
    have := step j
    omega
  unfold val at eq
  rw [A.role,A.tested] at eq
  exact deny j (.inr ⟨eq,(hdist j).trans (by unfold j; omega)⟩)

/-- §12.1. One bound works for both endpoint roles and every color. -/
theorem uniform_distance {p : Score (Palette n) ℕ} {d : Distance n}
    (hp : ∀ i, Measurable (Function.uncurry (p i))) (hd : ∀ s i, Measurable (d s i))
    (opt : ∀ i, Lower p i 0 ∧ Upper p i 0)
    (rays : ∀ r c, Nonempty (Ray p d r c)) :
    ∃ K, ∀ r c, Inside r (Goal p d r c K) := by
  choose k hk using fun (i : Bool × Palette n) =>
    force_distance hp hd opt (rays i.1 i.2).some
  refine ⟨Finset.univ.sup k,fun r c => (hk (r,c)).mono ?_⟩
  intro z hz
  rcases hz with h | ⟨h,e⟩
  · exact .inl h
  exact .inr ⟨h,e.trans (Finset.le_sup (Finset.mem_univ _))⟩

end Paper7.Barrier
