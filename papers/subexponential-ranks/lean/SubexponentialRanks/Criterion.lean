import SubexponentialRanks.Costs

/-! # Lemma 1, Theorem A(a)–(b) and Proposition 10, forward direction -/

open Set Filter
open scoped Classical
noncomputable section
namespace SubexponentialRanks
variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {R : X → X → Prop}

/-- The first common successful time for the finite set of edges at a point. -/
theorem deadline (G : LocallyFinite R) (p : ℕ → X → X → Prop)
    (m : ∀ n, Measurable fun z : X × X => p n z.1 z.2)
    (e : ∀ x y, R x y → ∀ᶠ n in atTop, p n x y) :
    ∃ w : X → ℕ, Measurable w ∧ ∀ x n, w x ≤ n → ∀ y, R x y → p n x y := by
  let works (x : X) (j : ℕ) := 0 < j ∧ ∀ n, j ≤ n → ∀ y, R x y → p n x y
  have yes (x) : ∃ j, works x j := by
    obtain ⟨j,hj⟩ := eventually_atTop.mp ((G.finite x).eventually_all.mpr (e x))
    exact ⟨j+1,by omega,fun n hn => hj n (by omega)⟩
  refine ⟨fun x => Nat.find (yes x),measurable_find yes (fun j => ?_),
    fun x => (Nat.find_spec (yes x)).2⟩
  have ok (n) : Measurable fun x => ∀ y, R x y → p n x y := by
    have t := (search G (p := fun x y => ¬ p n x y) (m n).not).not
    simpa only [not_exists,not_and,not_not] using t
  exact (measurable_const.and (Measurable.forall fun n => measurable_const.imp (ok n))).setOf

theorem cost_of_ranks (G : LocallyFinite R) {u : ℕ → X → ℤ} (h : Ranks R u) :
    ∃ w, Unbounded R w := by
  obtain ⟨w,m,t⟩ := deadline G (fun n x y => u n x < u n y)
    (fun n => (measurableSet_lt ((h.1 n).comp measurable_fst)
      ((h.1 n).comp measurable_snd)).mem) h.2.2
  refine ⟨w,m,?_⟩
  intro z hz i
  by_contra! le
  have inc : StrictMono (fun k => u i (z k)) :=
    strictMono_nat_of_lt_succ fun k => t _ i (le k) _ (hz k)
  exact infinite_range_of_injective inc.injective
    ((h.2.1 i).subset (range_subset_iff.mpr (fun k => mem_range_self (z k))))

/-- Lemma 1. Apply on the Borel subtype with the chosen directed relation. -/
theorem lemma1 (G : LocallyFinite R) :
    (∃ u, Ranks R u) ↔ ∃ w, Unbounded R w :=
  ⟨fun ⟨_,h⟩ => cost_of_ranks G h,fun ⟨_,h⟩ =>
    let ⟨u,r,_⟩ := ranks_of_cost G h
    ⟨u,r⟩⟩

/-- Proposition 10 only uses finite Borel classes exhausting the edges.
Acyclicity is used in the equivalent form of no repetitions on rays for this argument. -/
theorem proposition10_forward (G : LocallyFinite R)
    (acyclic : ∀ z, Ray R z → Function.Injective z)
    (E : ℕ → Setoid X) (m : ∀ n, Measurable fun z : X × X => (E n).r z.1 z.2)
    (fin : ∀ n x, {y | (E n).r x y}.Finite)
    (inc : ∀ i j, i ≤ j → ∀ x y, (E i).r x y → (E j).r x y)
    (covers : ∀ x y, R x y → ∃ n, (E n).r x y) : ∃ u, Ranks R u := by
  obtain ⟨w,mw,good⟩ := deadline G (fun i => (E i).r) m (fun x y e => by
    obtain ⟨k,hk⟩ := covers x y e
    exact (eventually_ge_atTop k).mono fun n hn => inc k n hn x y hk)
  refine (lemma1 G).mpr ⟨w,mw,?_⟩
  intro z ray i
  by_contra! small
  have mem (j : ℕ) : (E i).r (z 0) (z j) := by
    induction j with
    | zero => exact (E i).refl _
    | succ n h => exact (E i).trans h (good _ i (small n) _ (ray n))
  exact infinite_range_of_injective (acyclic z ray)
    ((fin i (z 0)).subset (range_subset_iff.mpr mem))

end SubexponentialRanks
