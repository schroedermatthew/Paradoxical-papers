import OccasionalBounds.Geometry

/-!
# Section 2. A proper integer metric from mutual listing addresses

Address `i` in a zero-based listing has positive number `i + 1`. An edge
between different points costs the larger of their two first such numbers.
The closed ball of radius `n` consists of the endpoints of paths whose total
cost is at most `n`. This describes the distance by all its integer sublevels.
-/

noncomputable section
open Set Filter
open scoped Classical

namespace OccasionalBounds

variable {X : Type} [MeasurableSpace X] {E : Setoid X}

namespace Paths

variable (D : Listing E)

/-- First positive number at which `x` names `y`. -/
def first {x y : X} (h : E.r x y) : ℕ := Nat.find (D.locate h) + 1

/-- Cost of the undirected edge between two distinct related points. -/
def cost {x y : X} (h : E.r x y) : ℕ :=
  max (first D h) (first D (E.iseqv.symm h))

/-- A path of cost at most `n`. Only distinct points are joined by an edge. -/
inductive Reach : ℕ → X → X → Prop where
  | stay (n : ℕ) (x : X) : Reach n x x
  | step {x y z : X} {r n : ℕ} (h : E.r x y) (ne : x ≠ y)
      (tail : Reach r y z) (budget : cost D h + r ≤ n) : Reach n x z

variable {D} {x y z : X} {n m : ℕ}

theorem first_le (D : Listing E) (h : E.r x y) :
    first D h ≤ n ↔ ∃ i, i < n ∧ D.atIndex x i = y := by
  constructor
  · exact fun hn => ⟨_, hn, Nat.find_spec (D.locate h)⟩
  · rintro ⟨i, hi, he⟩
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.find_min' (D.locate h) he) hi)

theorem cost_pos (D : Listing E) (h : E.r x y) : 0 < cost D h :=
  lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _)

theorem cost_symm (D : Listing E) (h : E.r x y) :
    cost D (E.iseqv.symm h) = cost D h := max_comm _ _

namespace Reach

theorem mono (h : Reach D n x y) (hn : n ≤ m) : Reach D m x y := by
  cases h with
  | stay => exact .stay _ _
  | step he ne t b => exact .step he ne t (b.trans hn)

theorem related (h : Reach D n x y) : E.r x y := by
  induction h with
  | stay => exact E.iseqv.refl _
  | step he _ _ _ ih => exact E.iseqv.trans he ih

theorem zero (h : Reach D 0 x y) : x = y := by
  cases h with
  | stay => rfl
  | step he _ _ b => have := cost_pos D he; omega

/-- Concatenate paths, adding the two budgets. -/
theorem triangle (h : Reach D n x y) (k : Reach D m y z) : Reach D (n + m) x z := by
  induction h with
  | stay => exact k.mono (Nat.le_add_left _ _)
  | step he ne _ b ih => exact .step he ne (ih k) (by omega)

theorem edge (D : Listing E) (h : E.r x y) (ne : x ≠ y) : Reach D (cost D h) x y :=
  .step h ne (.stay 0 y) (by simp)

/-- Reverse each edge and then reverse their order. -/
theorem symm (h : Reach D n x y) : Reach D n y x := by
  induction h with
  | stay => exact .stay _ _
  | step he ne _ b ih =>
    have rev := edge D (E.iseqv.symm he) ne.symm
    rw [cost_symm D he] at rev
    exact (ih.triangle rev).mono (by omega)

theorem large (D : Listing E) (h : E.r x y) : ∀ᶠ n in atTop, Reach D n x y := by
  by_cases he : x = y
  · subst y
    exact Eventually.of_forall fun n => .stay n x
  · exact (eventually_ge_atTop _).mono fun _ hn => (edge D h he).mono hn

/-- Record each visited point after the initial point, with exact total cost.
This lets us count paths themselves, including paths with different interiors
and the same endpoint. -/
inductive Travel (D : Listing E) : X → List X → X → ℕ → Prop where
  | nil (x : X) : Travel D x [] x 0
  | cons {x y z : X} {t : List X} {k : ℕ} (h : E.r x y) (ne : x ≠ y)
      (tail : Travel D y t z k) : Travel D x (y :: t) z (cost D h + k)

/-- Integer sublevels are exactly the sets of endpoints of bounded-cost paths. -/
theorem exists_path : Reach D n x y ↔ ∃ t k, Travel D x t y k ∧ k ≤ n := by
  constructor
  · intro h
    induction h with
    | stay => exact ⟨[], 0, .nil _, Nat.zero_le _⟩
    | step he ne _ b ih =>
      obtain ⟨t, k, h, hk⟩ := ih
      exact ⟨_, _, .cons he ne h, (Nat.add_le_add_left hk _).trans b⟩
  · rintro ⟨t, k, h, hk⟩
    suffices Reach D k x y from this.mono hk
    clear hk
    induction h with
    | nil => exact .stay _ _
    | cons he ne _ ih => exact .step he ne ih le_rfl

/-- On related pairs the least ball radius is attained as an actual path cost. -/
theorem minimum (D : Listing E) (h : E.r x y) :
    IsLeast {k | ∃ t, Travel D x t y k} (Nat.find (large D h).exists) := by
  have hex := (large D h).exists
  obtain ⟨t, k, ht, hk⟩ := exists_path.mp (Nat.find_spec hex)
  have hmin : ∀ m, (∃ s, Travel D x s y m) → Nat.find hex ≤ m := by
    rintro m ⟨s, hs⟩
    exact Nat.find_min' hex (exists_path.mpr ⟨s, m, hs, le_rfl⟩)
  exact ⟨⟨t, (le_antisymm hk (hmin k ⟨t, ht⟩)) ▸ ht⟩, fun _ hm => hmin _ hm⟩

/-- Keep both the endpoint and the full list of visited points. -/
def paths (D : Listing E) (n : ℕ) (x : X) : Set (X × List X) :=
  {p | ∃ k, Travel D x p.2 p.1 k ∧ k ≤ n}

/-- Every nonempty path in budget `n + 1` starts at one of the first
`n + 1` addresses and leaves a path in budget `n`. -/
theorem paths_finite (D : Listing E) (n : ℕ) (x : X) : (paths D n x).Finite := by
  induction n generalizing x with
  | zero =>
    refine (Set.finite_singleton (x, [])).subset ?_
    rintro ⟨z, t⟩ ⟨k, ht, hk⟩
    cases ht with
    | nil => rfl
    | cons h _ _ => have := cost_pos D h; omega
  | succ n ih =>
    let S (i : Fin (n + 1)) := (fun p : X × List X => (p.1, D.atIndex x i.val :: p.2)) ''
      paths D n (D.atIndex x i.val)
    have hf : (⋃ i, S i).Finite := Set.finite_iUnion fun i => (ih _).image _
    refine (hf.insert (x, [])).subset ?_
    rintro ⟨z, t⟩ ⟨k, ht, hk⟩
    cases ht with
    | nil => exact Set.mem_insert _ _
    | @cons _ y _ s m he _ tail =>
      have hp := cost_pos D he
      have hle : first D he ≤ n + 1 := (le_max_left _ _).trans
        ((Nat.le_add_right (cost D he) _).trans hk)
      obtain ⟨i, hi, heq⟩ := (first_le D he).mp hle
      refine Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, (z, s), ?_, ?_⟩)
      · change (z, s) ∈ paths D n (D.atIndex x i)
        rw [heq]
        exact ⟨m, tail, by omega⟩
      · exact Prod.ext rfl (congrArg (fun a => a :: s) heq)

/-- Each ball is the endpoint projection of finitely many paths. -/
theorem finite (D : Listing E) (n : ℕ) (x : X) : {y | Reach D n x y}.Finite := by
  refine ((paths_finite D n x).image Prod.fst).subset ?_
  intro y hy
  obtain ⟨t, k, ht, hk⟩ := exists_path.mp hy
  exact ⟨(y, t), ⟨k, ht, hk⟩, rfl⟩

/-- Decompose at the first edge. Testing its cost needs just the two
bounded address searches, even in the presence of repetitions. -/
theorem unfold_ball (D : Listing E) (n : ℕ) (x z : X) :
    Reach D n x z ↔ x = z ∨ ∃ r : Fin n, ∃ y, E.r x y ∧ x ≠ y ∧
      (∃ i, i < n - r.val ∧ D.atIndex x i = y) ∧
      (∃ j, j < n - r.val ∧ D.atIndex y j = x) ∧ Reach D r.val y z := by
  constructor
  · intro hz
    cases hz with
    | stay => exact .inl rfl
    | @step _ y _ r _ h ne t b =>
      have := cost_pos D h
      have hc : cost D h ≤ n - r := by omega
      obtain ⟨hx, hy⟩ := max_le_iff.mp hc
      exact .inr ⟨⟨r, by omega⟩, y, h, ne, (first_le D h).mp hx,
        (first_le D (E.iseqv.symm h)).mp hy, t⟩
  · rintro (rfl | ⟨r, y, h, ne, hx, hy, t⟩)
    · exact .stay _ _
    · have hc : cost D h ≤ n - r.val :=
        max_le ((first_le D h).mpr hx) ((first_le D (E.iseqv.symm h)).mpr hy)
      exact .step h ne t (by omega)

/-- Borel membership follows by recursion on the budget and tests in the
listing of the initial point. -/
theorem borel [MeasurableEq X] (D : Listing E) (n : ℕ) :
    Measurable fun p : X × X => Reach D n p.1 p.2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    simp only [unfold_ball D n]
    refine (measurable_fst.eq measurable_snd).or (Measurable.exists fun r => ?_)
    refine D.some measurable_fst fun g mg => ?_
    refine (measurable_fst.eq mg).not.and (Measurable.and ?_ (Measurable.and ?_ ?_))
    · exact Measurable.exists fun i => measurable_const.and
        (((D.borel i).comp measurable_fst).eq mg)
    · exact Measurable.exists fun j => measurable_const.and
        (((D.borel j).comp mg).eq measurable_fst)
    · exact (ih r.val r.isLt).comp (mg.prodMk measurable_snd)

end Reach
end Paths

/-- Section 2. The mutual-address path metric has finite Borel balls and
finite-distance relation exactly `E`. -/
def Listing.geometry [StandardBorelSpace X] (D : Listing E) : Geometry E where
  W n x := {y | Paths.Reach D n x y}
  finite := Paths.Reach.finite D
  borel := Paths.Reach.borel D
  sub _ _ _ h := Paths.Reach.related h
  large _ _ h := Paths.Reach.large D h
  self := Paths.Reach.stay
  zero _ _ h := Paths.Reach.zero h
  symm h := Paths.Reach.symm h
  mono h e := Paths.Reach.mono e h
  triangle h e := Paths.Reach.triangle h e

theorem geometry_exists [StandardBorelSpace X] (D : Listing E) : Nonempty (Geometry E) :=
  ⟨D.geometry⟩

end OccasionalBounds
