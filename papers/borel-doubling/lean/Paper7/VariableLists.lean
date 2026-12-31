import Paper7.Initial

/-!
# Paper 7, §10.2. Lists with variable finite lengths

At stage k the length may vary from list to list. It is constant along
each individual list and at least k. Values of next at final points are
ignored. Stabilization includes eventual existence of each successor.
-/

open Function Filter Set

namespace Paper7.Lists

variable {X : Type*} [MeasurableSpace X] {R : X → X → Prop}

/-- A Borel partition into ordered finite lists of length at least k. -/
structure Variable (R : X → X → Prop) (k : ℕ) where
  next : X → X
  pos : X → ℕ
  len : X → ℕ
  borel : Measurable next
  measurable_pos : Measurable pos
  measurable_len : Measurable len
  long : ∀ x, k ≤ len x
  small : ∀ x, pos x < len x
  step : ∀ x, pos x + 1 < len x → R x (next x)
  same : ∀ x, pos x + 1 < len x → len (next x) = len x
  rise : ∀ x, pos x + 1 < len x → pos (next x) = pos x + 1
  inj : ∀ x y, pos x + 1 < len x → pos y + 1 < len y → next x = next y → x = y
  prev : ∀ x, pos x ≠ 0 → ∃ y, pos y + 1 < len y ∧ next y = x

/-- Existing exact-length blocks are particular examples. -/
def Block.variable {k : ℕ} (b : Block R k) : Variable R k where
  next := b.next
  pos := b.pos
  len _ := k+2
  borel := b.borel
  measurable_pos := b.measurable_pos
  measurable_len := measurable_const
  long _ := by omega
  small := b.small
  step := b.step
  same _ _ := rfl
  rise := b.rise
  inj := b.inj
  prev := b.prev

namespace Variable

def Stabilizes (b : ∀ k, Variable R k) : Prop :=
  ∀ x, ∃ y, ∀ᶠ k in atTop, (b k).pos x + 1 < (b k).len x ∧ (b k).next x = y

variable {b : ∀ k, Variable R k}

/-- Eventual successors form a Borel injection with the same step bound. -/
theorem Stabilizes.limit (h : Stabilizes b) :
    ∃ f : X → X, Measurable f ∧ Injective f ∧ (∀ x, R x (f x)) ∧
      ∀ x, ∀ᶠ k in atTop, (b k).pos x + 1 < (b k).len x ∧ (b k).next x = f x := by
  choose f hf using h
  refine ⟨f,measurable_eventual (fun k => (b k).borel)
    (fun x => (hf x).mono fun _ hk => hk.2),?_,?_,hf⟩
  · intro x y e
    obtain ⟨k,hx,hy⟩ := ((hf x).and (hf y)).exists
    exact (b k).inj x y hx.1 hy.1 (hx.2.trans (e.trans hy.2.symm))
  · intro x
    obtain ⟨k,hk,he⟩ := (hf x).exists
    exact he ▸ (b k).step x hk

/-- Each point is eventually always first or eventually never first.
The finite set here is the entire set of possible predecessors of x. -/
theorem first_iff {f : X → X}
    (h : ∀ x, ∀ᶠ k in atTop, (b k).pos x + 1 < (b k).len x ∧ (b k).next x = f x)
    (x : X) (fin : {y | R y x}.Finite) :
    ∀ᶠ k in atTop, (b k).pos x = 0 ↔ x ∉ range f := by
  by_cases hx : x ∈ range f
  · obtain ⟨y,rfl⟩ := hx
    filter_upwards [h y] with k hk
    have e := (b k).rise y hk.1
    rw [hk.2] at e
    simp [e]
  · let : Fintype {y | R y x} := fin.fintype
    have hall : ∀ᶠ k in atTop, ∀ y : {y | R y x}, (b k).next y.val = f y.val :=
      eventually_all.mpr fun y => (h y.val).mono fun _ hk => hk.2
    filter_upwards [hall] with k hk
    refine iff_of_true ?_ hx
    by_contra hp
    obtain ⟨y,hy,he⟩ := (b k).prev x hp
    have hr : R y x := he ▸ (b k).step y hy
    exact hx ⟨y,(hk ⟨y,hr⟩).symm.trans he⟩

/-- Infinitely often first is precisely the omission condition. -/
theorem frequently_iff {f : X → X}
    (h : ∀ x, ∀ᶠ k in atTop, (b k).pos x + 1 < (b k).len x ∧ (b k).next x = f x)
    (x : X) (fin : {y | R y x}.Finite) :
    (∃ᶠ k in atTop, (b k).pos x = 0) ↔ x ∉ range f := by
  have e := first_iff h x fin
  constructor
  · intro hx
    obtain ⟨_,hk,he⟩ := (hx.and_eventually e).exists
    exact he.mp hk
  · intro hx
    exact (e.mono fun _ he => he.mpr hx).frequently

end Variable

/-- Cutting rays at lengths k+2 gives a witness at all stages, including
stage zero. Each original root is first at every stage. -/
def Rays.variable (r : Rays R) (k : ℕ) := (r.cut k).variable

theorem Rays.variable_stable (r : Rays R) : Variable.Stabilizes r.variable :=
  r.split.1

theorem Rays.root_first (r : Rays R) {x : X} (hx : x ∉ range r.next) (k : ℕ) :
    (r.variable k).pos x = 0 := by
  have hz : r.height x = 0 := Classical.byContradiction fun hn => hx (r.prev x hn)
  change r.height x % (k+2) = 0
  rw [hz,Nat.zero_mod]

end Paper7.Lists
