import FiniteDeadlines.Exhaustion

/-! §4, Lemma 6. Finitely many surviving classes per orbit suffice.
No uniform index bound or freeness is assumed. -/

namespace FiniteDeadlines
open MulAction
open scoped Classical

/-- Finitely many increasing tests that each succeed eventually have a common stage. -/
theorem common_stage {A : Type*} {s : Set A} (hs : s.Finite) (p : A → ℕ → Prop)
    (inc : ∀ a i j, i ≤ j → p a i → p a j) (ex : ∀ a ∈ s, ∃ n, p a n) :
    ∃ n, ∀ a ∈ s, p a n := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a t _ ht ih =>
    obtain ⟨i, hi⟩ := ex a (Set.mem_insert _ _)
    obtain ⟨j, hj⟩ := ih (fun b h => ex b (Set.mem_insert_of_mem _ h))
    refine ⟨max i j, ?_⟩
    rintro b (rfl | hb)
    · exact inc _ _ _ (le_max_left _ _) hi
    · exact inc _ _ _ (le_max_right _ _) (hj _ hb)

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
variable {F : ℕ → Setoid X}

def Tower.limit (h : Tower G F) : Setoid X where
  r x y := ∃ n, F n x y
  iseqv := by
    refine ⟨fun x => ⟨0, (F 0).refl x⟩, ?_, ?_⟩
    · rintro x y ⟨n, hn⟩
      exact ⟨n, (F n).symm hn⟩
    · rintro x y z ⟨i, hi⟩ ⟨j, hj⟩
      exact ⟨max i j, (F _).trans (h.inc (le_max_left i j) hi) (h.inc (le_max_right i j) hj)⟩

namespace Tower

variable (h : Tower G F) (u : ℕ → G)

/-- Indices of the first visits to the limit classes. -/
def keep (x : X) : Set ℕ :=
  {i | ∀ j, j < i → ¬ h.limit (u j • x) (u i • x)}

theorem keep_finite (x : X) (hf : (cell h.limit '' orbit G x).Finite) :
    (h.keep u x).Finite := by
  let c (i : ℕ) := cell h.limit (u i • x)
  refine Set.Finite.of_injOn (f := c) ?_ ?_ hf
  · exact fun i _ => ⟨u i • x, ⟨u i, rfl⟩, rfl⟩
  · intro i hi j hj e
    change cell h.limit (u i • x) = cell h.limit (u j • x) at e
    rcases lt_trichotomy i j with lt | eq | lt
    · exact (hj i lt (show u j • x ∈ cell h.limit (u i • x) by
        rw [e]; exact h.limit.refl _)).elim
    · exact eq
    · exact (hi j lt (show u i • x ∈ cell h.limit (u j • x) by
        rw [← e]; exact h.limit.refl _)).elim

theorem keep_hits (hu : Function.Surjective u) {x z : X} (hz : z ∈ orbit G x) :
    ∃ i ∈ h.keep u x, h.limit (u i • x) z := by
  have ex : ∃ i, h.limit (u i • x) z := by
    obtain ⟨g, rfl⟩ := hz
    obtain ⟨i, rfl⟩ := hu g
    exact ⟨i, h.limit.refl _⟩
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
  exact fun j hj r => Nat.find_min ex hj (h.limit.trans r (Nat.find_spec ex))

/-- The set V at a given stage. -/
def visits (n : ℕ) (x : X) : Set X :=
  {z | ∃ i ∈ h.keep u x, F n (u i • x) z}

theorem visits_self (h0 : u 0 = 1) (n : ℕ) (x : X) : x ∈ h.visits u n x := by
  refine ⟨0, fun _ hj => (Nat.not_lt_zero _ hj).elim, ?_⟩
  rw [h0, one_smul]

theorem visits_orbit (n : ℕ) {x z : X} (hz : z ∈ h.visits u n x) : orbitRel G X z x := by
  obtain ⟨i, _, r⟩ := hz
  exact (orbitRel G X).trans ((orbitRel G X).symm (h.inside r)) ⟨u i, rfl⟩

theorem visits_finite (n : ℕ) (x : X) (hf : (cell h.limit '' orbit G x).Finite) :
    (h.visits u n x).Finite := by
  have fin := (h.keep_finite u x hf).biUnion (t := fun i => cell (F n) (u i • x))
    (fun _ _ => h.finite n _)
  exact fin.subset fun z ⟨i, hi, r⟩ => Set.mem_iUnion₂.mpr ⟨i, hi, r⟩

/-- Saturating the earlier union of cells gives the later one. -/
theorem saturate {n m : ℕ} (le : n ≤ m) {x y : X}
    (sub : h.visits u n x ⊆ h.visits u n y) : h.visits u m x ⊆ h.visits u m y := by
  rintro z ⟨i, hi, r⟩
  obtain ⟨j, hj, a⟩ := sub (show u i • x ∈ h.visits u n x from ⟨i, hi, (F n).refl _⟩)
  exact ⟨j, hj, (F m).trans (h.inc le a) r⟩

/-- Finitely many matched representatives give an inclusion at one common stage. -/
theorem matched (hu : Function.Surjective u) {x y : X} (e : orbitRel G X x y)
    (hf : (cell h.limit '' orbit G x).Finite) : ∃ n, h.visits u n x ⊆ h.visits u n y := by
  let p (i n : ℕ) := u i • x ∈ h.visits u n y
  have inc (i n m) (le : n ≤ m) : p i n → p i m := by
    rintro ⟨j, hj, a⟩
    exact ⟨j, hj, h.inc le a⟩
  have ex (i) (_ : i ∈ h.keep u x) : ∃ n, p i n := by
    obtain ⟨j, hj, n, a⟩ := h.keep_hits u hu (x := y) (z := u i • x)
      ((orbitRel G X).trans (show orbitRel G X (u i • x) x from ⟨u i, rfl⟩) e)
    exact ⟨n, j, hj, a⟩
  obtain ⟨n, hn⟩ := common_stage (h.keep_finite u x hf) p inc ex
  refine ⟨n, ?_⟩
  rintro z ⟨i, hi, r⟩
  obtain ⟨j, hj, a⟩ := hn i hi
  exact ⟨j, hj, (F n).trans a r⟩

variable [MeasurableConstSMul G X]

theorem visits_test (n : ℕ) : Measurable fun p : X × X => p.2 ∈ h.visits u n p.1 := by
  change Measurable fun p : X × X => ∃ i, (∀ j, j < i →
    ¬ ∃ k, F k (u j • p.1) (u i • p.1)) ∧ F n (u i • p.1) p.2
  refine Measurable.exists fun i => Measurable.and (Measurable.forall fun j =>
    measurable_const.imp (Measurable.not (Measurable.exists fun k => ?_))) ?_
  · exact (h.test k).comp (((measurable_const_smul (u j)).comp measurable_fst).prodMk
      ((measurable_const_smul (u i)).comp measurable_fst))
  · exact (h.test n).comp (((measurable_const_smul (u i)).comp measurable_fst).prodMk
      measurable_snd)

variable [Countable G] [StandardBorelSpace X]

theorem visits_eq_test (h0 : u 0 = 1) (n : ℕ) :
    Measurable fun p : X × X => h.visits u n p.1 = h.visits u n p.2 := by
  have eq (x y : X) : h.visits u n x = h.visits u n y ↔
      (∃ g : G, g • x = y) ∧ ∀ g : G, g • x ∈ h.visits u n x ↔ g • x ∈ h.visits u n y := by
    constructor
    · intro e
      exact ⟨h.visits_orbit u n (z := y) (e.symm ▸ h.visits_self u h0 n y), by rw [e]; simp⟩
    · rintro ⟨he, ht⟩
      ext z
      constructor
      · intro hz
        obtain ⟨g, rfl⟩ := h.visits_orbit u n hz
        exact (ht g).mp hz
      · intro hz
        obtain ⟨g, rfl⟩ := (orbitRel G X).trans (h.visits_orbit u n hz) he
        exact (ht g).mpr hz
  simp_rw [eq]
  refine Measurable.and (Measurable.exists fun g =>
    ((measurable_const_smul g).comp measurable_fst).eq measurable_snd) ?_
  exact Measurable.forall fun g =>
    ((h.visits_test u n).comp
      (measurable_fst.prodMk ((measurable_const_smul g).comp measurable_fst))).iff
      ((h.visits_test u n).comp
        (measurable_snd.prodMk ((measurable_const_smul g).comp measurable_fst)))

end Tower

variable [Countable G] [MeasurableConstSMul G X] [StandardBorelSpace X]

/-- §4, Lemma 6. A hyperfinite subrelation of orbitwise finite index suffices. -/
theorem lemma6 (h : Tower G F) (hf : ∀ x, (cell h.limit '' orbit G x).Finite) :
    Hyperfinite G X := by
  obtain ⟨v, hv⟩ := exists_surjective_nat G
  let u : ℕ → G := fun n => Nat.casesOn n 1 v
  have hu : Function.Surjective u := by
    intro g
    obtain ⟨i, hi⟩ := hv g
    exact ⟨i+1, hi⟩
  have h0 : u 0 = 1 := rfl
  let V := h.visits u
  refine ⟨fun n => Setoid.ker (V n), ⟨h.visits_eq_test u h0, ?_, ?_, ?_⟩, ?_⟩
  · intro n x
    refine (h.visits_finite u n x (hf x)).subset ?_
    intro y (e : V n x = V n y)
    exact e.symm.subset (show y ∈ V n y from h.visits_self u h0 n y)
  · intro n m le x y (e : V n x = V n y)
    exact Set.Subset.antisymm (h.saturate u le e.subset) (h.saturate u le e.symm.subset)
  · intro n x y (e : V n x = V n y)
    exact h.visits_orbit u n (e.subset (show x ∈ V n x from h.visits_self u h0 n x))
  · intro x y e
    obtain ⟨i, hi⟩ := h.matched u hu e (hf x)
    obtain ⟨j, hj⟩ := h.matched u hu ((orbitRel G X).symm e) (hf y)
    exact ⟨max i j, Set.Subset.antisymm (h.saturate u (le_max_left _ _) hi)
      (h.saturate u (le_max_right _ _) hj)⟩

end FiniteDeadlines
