import SubexponentialRanks.Paths

/-! # §2. From an unbounded cost to ranks in the printed quadratic range -/

open Set Filter
open scoped Classical
noncomputable section
namespace SubexponentialRanks
variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {R : X → X → Prop} {w : X → ℕ}

omit [StandardBorelSpace X] in
theorem bounded_length (G : LocallyFinite R) (h : Unbounded R w) (m : ℕ) (x : X) :
    ∃ n, ¬ Long R (fun y => w y ≤ m) (n+1) x := by
  by_contra! bad
  obtain ⟨z,_,ray,le⟩ := ray_of_long G (x := x) (A := fun y => w y ≤ m) (fun n =>
    (bad n).shorten (Nat.le_succ n))
  obtain ⟨i,hi⟩ := h.2 z ray m
  exact (le i).not_gt hi

def height (G : LocallyFinite R) (h : Unbounded R w) (m : ℕ) (x : X) :=
  Nat.find (bounded_length G h m x)

omit [StandardBorelSpace X] in
theorem height_iff (G : LocallyFinite R) (h : Unbounded R w) (m : ℕ) (x : X) (n : ℕ) :
    n ≤ height G h m x ↔ Long R (fun y => w y ≤ m) n x := by
  constructor
  · cases n with
    | zero => exact fun _ => zero _ _ _
    | succ n => exact fun l => not_not.mp (Nat.find_min (bounded_length G h m x) l)
  · intro e
    by_contra! bad
    exact Nat.find_spec (bounded_length G h m x) (e.shorten (Nat.succ_le_of_lt bad))

theorem height_measurable (G : LocallyFinite R) (h : Unbounded R w) (m : ℕ) :
    Measurable (height G h m) := by
  apply measurable_find
  intro n
  exact (long_borel G (measurableSet_le h.1 measurable_const).mem (n+1)).not.setOf

def adjusted (G : LocallyFinite R) (h : Unbounded R w) (x : X) :=
  max (w x) (height G h (w x) x)

theorem adjusted_unbounded (G : LocallyFinite R) (h : Unbounded R w) :
    Unbounded R (adjusted G h) := by
  have meas : Measurable (fun p : X × ℕ => height G h p.2 p.1) :=
    measurable_from_prod_countable_left (height_measurable G h)
  refine ⟨h.1.max (meas.comp (measurable_id.prodMk h.1)),?_⟩
  intro z hz m
  obtain ⟨i,hi⟩ := h.2 _ hz m
  exact ⟨i,hi.trans_le (le_max_left _ _)⟩

omit [StandardBorelSpace X] in
/-- At most j distinct costs are available. Cut off the suffix starting
at the first occurrence of the top cost, if present. -/
theorem cut (G : LocallyFinite R) (h : Unbounded R w) (m : ℕ) (z : ℕ → X) (j n : ℕ)
    (low : ∀ i, i < n → w (z i) < j)
    (small : ∀ i, i < n → adjusted G h (z i) ≤ m)
    (edges : ∀ i, i+1 < n → R (z i) (z (i+1))) : n ≤ m * j := by
  induction j generalizing n with
  | zero =>
    by_cases e : n = 0
    · simp [e]
    exact False.elim ((Nat.not_lt_zero _) (low 0 (by omega)))
  | succ j ih =>
    rw [Nat.mul_succ]
    by_cases top : ∃ k, k < n ∧ w (z k) = j
    · let k := Nat.find top
      have hk : k < n ∧ w (z k) = j := Nat.find_spec top
      have pre : k ≤ m * j := by
        refine ih k ?_ (fun i a => small i (by omega)) (fun i a => edges i (by omega))
        intro i hi
        have a := low i (by omega)
        have b : w (z i) ≠ j := fun e => Nat.find_min top hi ⟨by omega,e⟩
        omega
      have last : n-k ≤ height G h (w (z k)) (z k) := by
        apply (height_iff ..).mpr
        refine ⟨fun i => z (k+i),rfl,?_,fun i hi => edges (k+i) (by omega)⟩
        intro i hi
        rw [hk.2]
        exact Nat.le_of_lt_succ (low _ (by omega))
      have s := (max_le_iff.mp (small k hk.1)).2
      omega
    · push Not at top
      have a := ih n (fun i hi => by have := low i hi; have := top i hi; omega) small edges
      omega

theorem quadratic (G : LocallyFinite R) (h : Unbounded R w) (m : ℕ) (x : X) :
    height G (adjusted_unbounded G h) m x ≤ m*(m+1) := by
  obtain ⟨z,_,small,e⟩ := (height_iff G (adjusted_unbounded G h) m x _).mp le_rfl
  exact cut G h m z (m+1) _ (fun i hi => Nat.lt_succ_of_le (max_le_iff.mp (small i hi)).1) small e

/-- Lemma 1, reverse implication, with the extra assertion after its proof. -/
theorem ranks_of_cost (G : LocallyFinite R) (h : Unbounded R w) :
    ∃ u, Ranks R u ∧ ∀ n x, u n x ∈ Icc (-(↑(n*(n+1) : ℕ) : ℤ)) 0 := by
  let c := adjusted G h
  let H := height G (adjusted_unbounded G h)
  let u (m : ℕ) (x : X) : ℤ := -(H m x : ℤ)
  have limit (n x) : u n x ∈ Icc (-(↑(n*(n+1) : ℕ) : ℤ)) 0 := by
    have b : H n x ≤ n*(n+1) := quadratic G h n x
    simp only [u,mem_Icc]
    omega
  refine ⟨u,⟨?_,?_,?_⟩,limit⟩
  · exact fun m => (show Measurable (fun n : ℕ => -(n:ℤ)) from Measurable.of_discrete).comp
      (height_measurable G (adjusted_unbounded G h) m)
  · intro n
    exact (finite_Icc (-(↑(n*(n+1) : ℕ) : ℤ)) 0).subset (range_subset_iff.mpr (limit n))
  · intro x y e
    filter_upwards [eventually_ge_atTop (c x)] with n hn
    have a : H n y + 1 ≤ H n x := (height_iff G (adjusted_unbounded G h) n x _).mpr
      (((height_iff G (adjusted_unbounded G h) n y _).mp le_rfl).prepend e hn)
    unfold u
    omega

end SubexponentialRanks
