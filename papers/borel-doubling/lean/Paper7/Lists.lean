import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Paper 7, §§10.1–10.2. Rays, ordered lists and the limit successor

R is a fixed allowed-step relation throughout (in the paper, distance at
most the common step bound). The length of list number k is k + 2. -/

open Function Filter Set
namespace Paper7.Lists

variable {X : Type*} [MeasurableSpace X] {R : X → X → Prop}

/-- An injective successor with a Borel height, increasing by one, whose
zero set is exactly the set of initial points. -/
structure Rays (R : X → X → Prop) where
  next : X → X
  borel : Measurable next
  inj : Injective next
  step : ∀ x, R x (next x)
  height : X → ℕ
  measurable_height : Measurable height
  rise : ∀ x, height (next x) = height x + 1
  prev : ∀ x, height x ≠ 0 → x ∈ range next

/-- The successor's value at the last point is ignored. Each noninitial
point has exactly one predecessor. -/
structure Block (R : X → X → Prop) (k : ℕ) where
  next : X → X
  pos : X → ℕ
  borel : Measurable next
  measurable_pos : Measurable pos
  small : ∀ x, pos x < k + 2
  step : ∀ x, pos x + 1 < k + 2 → R x (next x)
  rise : ∀ x, pos x + 1 < k + 2 → pos (next x) = pos x + 1
  inj : ∀ x y, pos x + 1 < k + 2 → pos y + 1 < k + 2 → next x = next y → x = y
  prev : ∀ x, pos x ≠ 0 → ∃ y, pos y + 1 < k + 2 ∧ next y = x

theorem Rays.root (r : Rays R) (x : X) :
    ∃! y, y ∉ range r.next ∧ r.next^[r.height x] y = x := by
  suffices h : ∀ n, ∀ z, r.height z = n → ∃ y, y ∉ range r.next ∧ r.next^[n] y = z by
    obtain ⟨y,hy,he⟩ := h _ x rfl
    exact ⟨y, ⟨hy,he⟩, fun _ hz => r.inj.iterate _ (hz.2.trans he.symm)⟩
  intro n
  induction n with
  | zero =>
    intro z ez
    refine ⟨z,?_,rfl⟩
    rintro ⟨w,rfl⟩
    rw [r.rise] at ez
    omega
  | succ n ih =>
    intro z ez
    obtain ⟨w,rfl⟩ := r.prev z (by omega)
    rw [r.rise] at ez
    obtain ⟨y,hy,he⟩ := ih w (by omega)
    exact ⟨y,hy, by rw [iterate_succ_apply',he]⟩

/-- On each ray the cuts are at precisely the multiples of the length. -/
def Rays.cut (r : Rays R) (k : ℕ) : Block R k where
  next := r.next
  pos x := r.height x % (k+2)
  borel := r.borel
  measurable_pos := (measurable_of_countable (fun a : ℕ => a % (k+2))).comp r.measurable_height
  small _ := Nat.mod_lt _ (by omega)
  step x _ := r.step x
  rise x h := by
    rw [r.rise, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k+2 by omega), Nat.mod_eq_of_lt h]
  inj _ _ _ _ he := r.inj he
  prev x hx := by
    obtain ⟨y,rfl⟩ := r.prev x (fun h => hx (by rw [h, Nat.zero_mod]))
    refine ⟨y,?_,rfl⟩
    by_contra! hh
    have hm := Nat.mod_lt (r.height y) (show 0 < k+2 by omega)
    have e : r.height y % (k+2) + 1 = k+2 := by omega
    rw [r.rise, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < k+2 by omega), e, Nat.mod_self] at hx
    contradiction

def Stable (b : ∀ k, Block R k) : Prop :=
  ∀ x, ∃ y, ∀ᶠ k in atTop, (b k).pos x + 1 < k + 2 ∧ (b k).next x = y

def Bounded (b : ∀ k, Block R k) : Prop :=
  ∀ x, ∃ n, ∀ k, (b k).pos x ≤ n

theorem Rays.split (r : Rays R) : Stable r.cut ∧ Bounded r.cut := by
  constructor
  · intro x
    refine ⟨r.next x, ?_⟩
    filter_upwards [eventually_ge_atTop (r.height x)] with k hk
    exact ⟨Nat.succ_lt_succ ((Nat.mod_le _ _).trans_lt (Nat.lt_succ_of_le hk)), rfl⟩
  · exact fun x => ⟨r.height x, fun _ => Nat.mod_le _ _⟩

/-- An eventual value is Borel even without a uniform stabilization time. -/
theorem measurable_eventual {f : X → X} {u : ℕ → X → X} (hu : ∀ k, Measurable (u k))
    (h : ∀ x, ∀ᶠ k in atTop, u k x = f x) : Measurable f := by
  intro s hs
  have e : f ⁻¹' s = ⋃ m : ℕ, ⋂ k : ℕ, ⋂ (_ : m ≤ k), (u k) ⁻¹' s := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_iInter, ← eventually_atTop]
    constructor
    · intro hx
      filter_upwards [h x] with k hk
      exact hk.symm ▸ hx
    · intro hx
      obtain ⟨k,hk,he⟩ := (hx.and (h x)).exists
      exact he ▸ hk
  rw [e]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun _ => (hu k) hs

variable {b : ∀ k, Block R k}

/-- A collision in the limit would already occur on every sufficiently late list. -/
theorem Stable.limit (h : Stable b) :
    ∃ f : X → X, Measurable f ∧ Injective f ∧ (∀ x, R x (f x)) ∧
      ∀ x, ∀ᶠ k in atTop, (b k).pos x + 1 < k + 2 ∧ (b k).next x = f x := by
  choose f hf using h
  refine ⟨f, measurable_eventual (fun k => (b k).borel) (fun x => (hf x).mono
    (fun _ hk => hk.2)), ?_, ?_, hf⟩
  · intro x y e
    obtain ⟨k,hx,hy⟩ := ((hf x).and (hf y)).exists
    exact (b k).inj x y hx.1 hy.1 (hx.2.trans (e.trans hy.2.symm))
  · intro x
    obtain ⟨k,hk,he⟩ := (hf x).exists
    exact he ▸ (b k).step x hk

/-- A predecessor chain of length j appears simultaneously on all late lists. -/
theorem finite_past {f : X → X} (hb : Bounded b)
    (hf : ∀ x, ∀ᶠ k in atTop, (b k).pos x + 1 < k + 2 ∧ (b k).next x = f x) :
    ∀ x, ∃ j : ℕ, x ∉ range f^[j+1] := by
  have h (y : X) (j : ℕ) : ∀ᶠ k in atTop, (b k).pos (f^[j] y) = (b k).pos y + j := by
    induction j with
    | zero => exact Eventually.of_forall (fun _ => rfl)
    | succ j ih =>
      filter_upwards [ih,hf (f^[j] y)] with k hk hs
      rw [iterate_succ_apply', ← hs.2, (b k).rise _ hs.1, hk, Nat.add_assoc]
  intro x
  obtain ⟨j,hj⟩ := hb x
  refine ⟨j,?_⟩
  rintro ⟨y,hy⟩
  obtain ⟨k,hk⟩ := (h y (j+1)).exists
  rw [hy] at hk
  have := hj k
  omega

open Classical in
/-- The least failed predecessor length minus one is a Borel height. -/
theorem from_finite_past [StandardBorelSpace X] {f : X → X}
    (hm : Measurable f) (hi : Injective f) (hs : ∀ x, R x (f x))
    (hp : ∀ x, ∃ j : ℕ, x ∉ range f^[j+1]) : Nonempty (Rays R) := by
  let d := fun x => Nat.find (hp x)
  have hd x : x ∉ range f^[d x + 1] := Nat.find_spec (hp x)
  refine ⟨⟨f,hm,hi,hs,d,measurable_find hp ?_,?_,?_⟩⟩
  · intro k
    exact (((hm.iterate (k+1)).measurableEmbedding (hi.iterate _)).measurableSet_range).compl
  · intro x
    apply le_antisymm
    · apply Nat.find_min'
      rintro ⟨y,he⟩
      rw [iterate_succ_apply'] at he
      exact hd x ⟨y,hi he⟩
    · have hn := hd (f x)
      generalize he : d (f x) = i at hn ⊢
      cases i with
      | zero => exact (hn ⟨x,rfl⟩).elim
      | succ i =>
        apply Nat.succ_le_succ
        apply Nat.find_min'
        rintro ⟨y,hy⟩
        exact hn ⟨y, by rw [iterate_succ_apply',hy]⟩
  · intro x hx
    by_contra he
    exact hx (Nat.eq_zero_of_le_zero (Nat.find_min' (hp x) he))

/-- Section 10, (2) ↔ (4), keeping the same allowed steps in both directions. -/
theorem rays_iff_lists [StandardBorelSpace X] : Nonempty (Rays R) ↔
    ∃ b : ∀ k, Block R k, Stable b ∧ Bounded b := by
  constructor
  · rintro ⟨r⟩
    exact ⟨r.cut,r.split⟩
  · rintro ⟨b,h,hb⟩
    obtain ⟨f,hm,hi,hs,hf⟩ := h.limit
    exact from_finite_past hm hi hs (finite_past hb hf)

end Paper7.Lists
