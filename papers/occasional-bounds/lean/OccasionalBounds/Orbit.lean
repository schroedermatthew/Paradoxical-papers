import OccasionalBounds.Paths

/-!
# Section 5. A proper word length and its orbit balls

The letter at index `i` and its inverse both cost `i + 1`. The possible
products of words in any fixed budget form a finite set of group elements,
independent of the base point. The action need not be free.
-/

noncomputable section
open Set Filter
open scoped Classical

namespace OccasionalBounds

variable {G : Type} [Group G]

namespace Orbit

abbrev Word := List (ℕ × Bool)

/-- The sign selects the listed element or its inverse. -/
def letter (e : ℕ → G) (a : ℕ × Bool) : G :=
  if a.2 then (e a.1)⁻¹ else e a.1

def weight : Word → ℕ
  | [] => 0
  | a :: t => a.1 + 1 + weight t

def value (e : ℕ → G) : Word → G
  | [] => 1
  | a :: t => letter e a * value e t

theorem weight_append (s t : Word) : weight (s ++ t) = weight s + weight t := by
  induction s with
  | nil => simp [weight]
  | cons a s ih => simp only [List.cons_append, weight, ih, Nat.add_assoc]

theorem value_append (e : ℕ → G) (s t : Word) : value e (s ++ t) = value e s * value e t := by
  induction s with
  | nil => simp [value]
  | cons a s ih => simp only [List.cons_append, value, ih, mul_assoc]

/-- Reverse the order of the letters and change every sign. -/
def reverse : Word → Word
  | [] => []
  | a :: t => reverse t ++ [(a.1, !a.2)]

theorem weight_reverse (w : Word) : weight (reverse w) = weight w := by
  induction w with
  | nil => rfl
  | cons a t ih => simp [reverse, weight_append, weight, ih, Nat.add_comm]

theorem value_reverse (e : ℕ → G) (w : Word) : value e (reverse w) = (value e w)⁻¹ := by
  induction w with
  | nil => simp [value, reverse]
  | cons a t ih =>
    rcases a with ⟨i, b⟩
    cases b <;> simp [value, reverse, value_append, ih, letter]

/-- The group ball, before applying the action. -/
def ball (e : ℕ → G) (n : ℕ) : Set G :=
  {g | ∃ w, weight w ≤ n ∧ value e w = g}

/-- Bounded-cost words have finitely many possible first letters, and
each nonempty word decreases the remaining budget. -/
theorem finite_ball (e : ℕ → G) (n : ℕ) : (ball e n).Finite := by
  induction n with
  | zero =>
    refine (Set.finite_singleton 1).subset ?_
    rintro _ ⟨_ | ⟨⟨i, b⟩, t⟩, hw, rfl⟩
    · rfl
    · simp only [weight] at hw
      omega
  | succ n ih =>
    let S (p : Fin (n + 1) × Bool) :=
      (fun g => letter e (p.1.val, p.2) * g) '' ball e n
    have hf : (⋃ p, S p).Finite := Set.finite_iUnion fun _ => ih.image _
    refine (hf.insert 1).subset ?_
    rintro _ ⟨_ | ⟨⟨i, b⟩, t⟩, hw, rfl⟩
    · exact Set.mem_insert _ _
    · change i + 1 + weight t ≤ n + 1 at hw
      exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr
        ⟨(⟨i, by omega⟩, b), value e t, ⟨t, by omega, rfl⟩, rfl⟩)

theorem eventually_mem {e : ℕ → G} (he : Function.Surjective e) (g : G) :
    ∀ᶠ n in atTop, g ∈ ball e n := by
  obtain ⟨i, rfl⟩ := he g
  refine (eventually_ge_atTop (i + 1)).mono fun n hn => ⟨[(i, false)], hn, ?_⟩
  simp [value, letter]

/-- The least budget is the minimum total word cost, even if the listing repeats. -/
theorem minimum {e : ℕ → G} (he : Function.Surjective e) (g : G) :
    IsLeast {k | ∃ w, value e w = g ∧ weight w = k}
      (Nat.find (eventually_mem he g).exists) := by
  have hex := (eventually_mem he g).exists
  obtain ⟨w, hw, hg⟩ := Nat.find_spec hex
  exact ⟨⟨w, hg, le_antisymm hw (Nat.find_min' hex ⟨w, le_rfl, hg⟩)⟩,
    fun _ ⟨v, hv, hk⟩ => Nat.find_min' hex ⟨v, hk.le, hv⟩⟩

variable {X : Type} [MeasurableSpace X] [MulAction G X] {E : Setoid X}

/-- Section 5. The radius-`n` orbit ball is precisely the image of the
group ball under evaluation at the given point. -/
def geometry [Countable G] [StandardBorelSpace X] (e : ℕ → G) (he : Function.Surjective e)
    (act : ∀ g : G, Measurable (fun x : X => g • x))
    (orb : ∀ x y, E.r x y ↔ ∃ g : G, g • x = y) : Geometry E where
  W n x := (fun g : G => g • x) '' ball e n
  finite n _ := (finite_ball e n).image _
  borel n := Measurable.exists fun g => measurable_const.and
    (((act g).comp measurable_fst).eq measurable_snd)
  sub _ x y h := by
    obtain ⟨g, _, hg⟩ := h
    exact (orb x y).mpr ⟨g, hg⟩
  large x y h := by
    obtain ⟨g, hg⟩ := (orb x y).mp h
    exact (eventually_mem he g).mono fun _ hn => ⟨g, hn, hg⟩
  self _ x := ⟨1, ⟨[], Nat.zero_le _, rfl⟩, one_smul G x⟩
  zero x y h := by
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := h
    cases w with
    | nil => exact (one_smul G x).symm
    | cons a t => simp only [weight] at hw; omega
  symm := by
    rintro n x _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨(value e w)⁻¹, ⟨reverse w, (weight_reverse w).le.trans hw, value_reverse e w⟩,
      inv_smul_smul _ _⟩
  mono := by
    rintro n m x y h ⟨g, ⟨w, hw, hv⟩, hg⟩
    exact ⟨g, ⟨w, hw.trans h, hv⟩, hg⟩
  triangle := by
    rintro n m x _ _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨value e t * value e s, ⟨t ++ s, ?_, value_append _ _ _⟩, mul_smul _ _ _⟩
    rw [weight_append, Nat.add_comm n m]
    exact Nat.add_le_add ht hs

end Orbit

/-- Section 5. Each fixed address has finite fibers and a single finite
set of group moves covers the orbit balls of any given radius. -/
theorem orbit_geometry [Countable G] {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction G X] {E : Setoid X}
    (act : ∀ g : G, Measurable (fun x : X => g • x))
    (orb : ∀ x y, E.r x y ↔ ∃ g : G, g • x = y) :
    ∃ D : Listing E, (∀ i y, {x | D.atIndex x i = y}.Finite) ∧
      ∃ B : Geometry E, ∀ r, ∃ T : Finset G, ∀ x y, y ∈ B.W r x → ∃ g ∈ T, g • x = y := by
  obtain ⟨e, he⟩ := exists_surjective_nat G
  let a : ℕ → G := fun n => Nat.casesOn n 1 e
  let D : Listing E := {
    atIndex := fun x i => a i • x
    first := one_smul G
    borel := fun i => act (a i)
    range_eq := by
      intro x
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact (orb _ _).mpr ⟨a i, rfl⟩
      · intro h
        obtain ⟨g, hg⟩ := (orb x y).mp h
        obtain ⟨i, rfl⟩ := he g
        exact ⟨i + 1, hg⟩ }
  refine ⟨D, fun i y => ?_, Orbit.geometry e he act orb, fun r => ?_⟩
  · exact (Set.finite_singleton y).preimage (MulAction.injective (a i)).injOn
  · refine ⟨(Orbit.finite_ball e r).toFinset, ?_⟩
    rintro x y ⟨g, hg, hxy⟩
    exact ⟨g, (Set.Finite.mem_toFinset _).mpr hg, hxy⟩

end OccasionalBounds
