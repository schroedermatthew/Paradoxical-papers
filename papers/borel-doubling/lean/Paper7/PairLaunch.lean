import Paper7.PairBorel

/-!
# Paper 7, §8.1. Launches and the latest visit

A slot at each vertex is reserved for the launch. The labelled transition goes
to a non-launch slot, and is injective on all slots. This includes an injection
of n+1 copies into n copies after embedding the outputs as the last n slots.
-/

noncomputable section
open Classical Filter

namespace Paper7.Pairing

variable {I J X : Type*}

def step (g : I → X ≃ X) (d : X → J → I × J) (z : X × J) : X × J :=
  (g (d z.1 z.2).1 z.1, (d z.1 z.2).2)

/-- A bounded table of outgoing arrows paired with input slots. -/
structure Launch (g : I → X ≃ X) (J : Type*) where
  d : X → J → I × J
  start : J
  inj : Function.Injective (step g d)
  fresh : ∀ x j, (d x j).2 ≠ start

namespace Launch

variable {g : I → X ≃ X} (L : Launch g J)

/-- Two occurrences in any launches at the same slot have the same time. -/
theorem unique_time {m n : ℕ} {x y : X}
    (h : (step g L.d)^[m] (x, L.start) = (step g L.d)^[n] (y, L.start)) :
    m = n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [Function.iterate_succ_apply'] at h
      exact (L.fresh _ _ (congrArg Prod.snd h.symm)).elim
  | succ m ih =>
    rw [Function.iterate_succ_apply'] at h
    cases n with
    | zero => exact (L.fresh _ _ (congrArg Prod.snd h)).elim
    | succ n =>
      rw [Function.iterate_succ_apply'] at h
      exact congrArg Nat.succ (ih (L.inj h))

variable [Fintype J]

/-- All slots reached at time n. -/
def arrivals (n : ℕ) (x : X) : Finset J :=
  Finset.univ.filter fun j => ∃ y, (step g L.d)^[n] (y, L.start) = (x, j)

theorem mem_arrivals {n : ℕ} {x : X} {j : J} :
    j ∈ L.arrivals n x ↔ ∃ y, (step g L.d)^[n] (y, L.start) = (x, j) := by simp [arrivals]

theorem times_finite (x : X) : Set.Finite {n | (L.arrivals n x).Nonempty} := by
  have h : ∀ j, {n | j ∈ L.arrivals n x}.Subsingleton := by
    intro j m hm n hn
    obtain ⟨y, hy⟩ := L.mem_arrivals.mp hm
    obtain ⟨z, hz⟩ := L.mem_arrivals.mp hn
    exact L.unique_time (hy.trans hz.symm)
  refine (Set.finite_iUnion fun j => (h j).finite).subset ?_
  rintro n ⟨j, hj⟩
  exact Set.mem_iUnion.mpr ⟨j, hj⟩

theorem latest_exists (x : X) : ∃ n, (L.arrivals n x).Nonempty ∧
    ∀ m, (L.arrivals m x).Nonempty → m ≤ n :=
  by
    have h := L.times_finite x
    have h0 : 0 ∈ h.toFinset := h.mem_toFinset.mpr ⟨L.start, L.mem_arrivals.mpr ⟨x, rfl⟩⟩
    obtain ⟨n, hn, h'⟩ := h.toFinset.exists_max_image id ⟨0, h0⟩
    exact ⟨n, h.mem_toFinset.mp hn, fun m hm => h' m (h.mem_toFinset.mpr hm)⟩

def rank (x : X) : ℕ := (L.latest_exists x).choose

theorem latest (x : X) : (L.arrivals (L.rank x) x).Nonempty ∧
    ∀ m, (L.arrivals m x).Nonempty → m ≤ L.rank x := (L.latest_exists x).choose_spec

/-- The slot selection is fixed separately for each finite list. -/
def select (s : Finset J) (fallback : J) : J :=
  if h : s.Nonempty then h.choose else fallback

def best (x : X) : J := select (L.arrivals (L.rank x) x) L.start

def arrow (x : X) : I := (L.d x (L.best x)).1

theorem strictly_increases (x : X) : L.rank x < L.rank (parent g L.arrow x) := by
  have hb : L.best x ∈ L.arrivals (L.rank x) x := by
    rw [best, select, dite_eq_left (L.latest x).1]
    exact (L.latest x).1.choose_spec
  obtain ⟨y, hy⟩ := L.mem_arrivals.mp hb
  apply (L.latest _).2 (L.rank x + 1)
  refine ⟨(L.d x (L.best x)).2, L.mem_arrivals.mpr ⟨y, ?_⟩⟩
  rw [Function.iterate_succ_apply', hy]
  rfl

def lastSlot : ℕ → X → J
  | 0, x => select (L.arrivals 0 x) L.start
  | n+1, x => select (L.arrivals (n+1) x) (lastSlot n x)

theorem lastSlot_eq (x : X) {n : ℕ} (hn : L.rank x ≤ n) : L.lastSlot n x = L.best x := by
  induction n with
  | zero =>
    have h : L.rank x = 0 := by omega
    rw [lastSlot, best, h]
  | succ n ih =>
    rw [lastSlot]
    by_cases h : (L.arrivals (n+1) x).Nonempty
    · have e : L.rank x = n+1 := le_antisymm hn ((L.latest x).2 _ h)
      rw [best, e, select, select, dite_eq_left h, dite_eq_left h]
    · have ne : L.rank x ≠ n+1 := fun he => h (he ▸ (L.latest x).1)
      rw [select, dite_eq_right h, ih (by omega)]

def guess (n : ℕ) (x : X) : I := (L.d x (L.lastSlot n x)).1

theorem stabilizes (x : X) : ∀ᶠ n in atTop, L.guess n x = L.arrow x := by
  filter_upwards [eventually_ge_atTop (L.rank x)] with n hn
  rw [guess, L.lastSlot_eq x hn, arrow]

/-- Compute the next arrivals by looking back through each generator. -/
def readArrivals (z : I → (J → I × J) × Finset J) : Finset J :=
  Finset.univ.filter fun k => ∃ i, ∃ j ∈ (z i).2, (z i).1 j = (i,k)

theorem arrivals_succ (n : ℕ) : L.arrivals (n+1) = readArrivals ∘
    (fun x i => (L.d ((g i).symm x), L.arrivals n ((g i).symm x))) := by
  ext x k
  simp only [Function.comp_apply, readArrivals, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_arrivals]
  constructor
  · rintro ⟨y, hy⟩
    rw [Function.iterate_succ_apply'] at hy
    generalize he : (step g L.d)^[n] (y, L.start) = z at hy
    obtain ⟨u,j⟩ := z
    let i := (L.d u j).1
    have hx : (g i).symm x = u := (g i).symm_apply_eq.mpr (congrArg Prod.fst hy.symm)
    refine ⟨i,j,?_⟩
    rw [hx]
    exact ⟨⟨y, he⟩, Prod.ext rfl (congrArg (Prod.snd (α := X)) hy)⟩
  · rintro ⟨i, j, ⟨y, hy⟩, hj⟩
    refine ⟨y, ?_⟩
    rw [Function.iterate_succ_apply', hy]
    simp [step, hj]

end Launch
end Paper7.Pairing

