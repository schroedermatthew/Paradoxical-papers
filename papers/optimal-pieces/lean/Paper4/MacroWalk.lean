import Paper4.FourExact

/-!
# Paper 4: walks of forced choices in the second limit (Sections 9.3 to 9.6)

Now both angles tend to zero. In the limit C edges do not move a point any more, and B edges move it by the rotation `refR`. We
collect what remains in the structure `MacroWalk` and draw the combinatorial conclusions. Between two B edges a stretch of C edges
puts the point at the position of a mark, and a run of B edges does not join two such positions. So walks are short. A walk from a
mark either has no B edges, or it starts with all its B edges and then follows C edges with one and the same label.
-/

namespace Paper4

open scoped RealInnerProductSpace

local notation "𝔽" => EuclideanSpace ℝ (Fin 4)

/-- The B edges. -/
def Kind.isB : Kind → Bool
  | .up => true
  | .down => true
  | _ => false

theorem Kind.eq_of_isB {k : Kind} (h : k.isB = true) : k = .up ∨ k = .down := by
  cases k
  · exact Or.inl rfl
  · exact Or.inr rfl
  all_goals exact absurd h (by simp [Kind.isB])

theorem Kind.eq_of_not_isB {k : Kind} (h : k.isB = false) : (∃ c, k = .fwd c) ∨ ∃ c, k = .bwd c := by
  cases k
  · exact absurd h (by simp [Kind.isB])
  · exact absurd h (by simp [Kind.isB])
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

/-- A walk in the second limit. -/
structure MacroWalk (l : ℕ) (k : ℕ → Kind) (Z : ℕ → 𝔽) : Prop where
  ne : ∀ i < l, Z i ≠ 0 ∧ Z (i + 1) ≠ 0
  next : ∀ i, i + 1 < l → (k i).Next (k (i + 1))
  up : ∀ i < l, k i = .up → Z (i + 1) = refR (Z i) ∧ ⟪Z (i + 1), refW⟫ ≤ 0
  down : ∀ i < l, k i = .down → Z i = refR (Z (i + 1)) ∧ ⟪Z i, refW⟫ ≤ 0
  stay : ∀ i < l, (k i).isB = false → Z (i + 1) = Z i
  pin_end : ∀ i, i + 1 < l → ∀ c, k i = .fwd c → (k (i + 1)).isB = true → AtMark (Z i)
  pin_start : ∀ i, i + 1 < l → (k i).isB = true → ∀ c, k (i + 1) = .bwd c → AtMark (Z (i + 1))
  pin_turn : ∀ i, i + 1 < l → ∀ c, k i = .fwd c → (k (i + 1)).isB = false → k (i + 1) ≠ .fwd c → AtMark (Z i)
  short : ∀ u, u + 24 ≤ l → ¬(∀ j < 24, ∃ c, k (u + j) = .fwd c) ∧ ¬(∀ j < 24, ∃ c, k (u + j) = .bwd c)

namespace MacroWalk

variable {l : ℕ} {k : ℕ → Kind} {Z : ℕ → 𝔽} (h : MacroWalk l k Z)
include h

/-- C edges do not move the point. -/
theorem const {u v : ℕ} (huv : u ≤ v) (hv : v ≤ l) (hc : ∀ i, u ≤ i → i < v → (k i).isB = false) : Z v = Z u := by
  induction v, huv using Nat.le_induction with
  | base => rfl
  | succ v huv ih =>
    rw [h.stay v (by omega) (hc v huv (Nat.lt_succ_self v)), ih (by omega) fun i h1 h2 => hc i h1 (by omega)]

/-- A run of B edges has one direction. -/
theorem direction {u v : ℕ} (huv : u < v) (hv : v ≤ l) (hB : ∀ i, u ≤ i → i < v → (k i).isB = true) :
    (∀ i, u ≤ i → i < v → k i = .up) ∨ ∀ i, u ≤ i → i < v → k i = .down := by
  have key : ∀ i, u ≤ i → i < v → k i = k u := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => intro _; rfl
    | succ i hi ih =>
      intro hiv
      have h1 := ih (by omega)
      have h2 := h.next i (by omega)
      rcases Kind.eq_of_isB (hB (i + 1) (by omega) hiv) with h3 | h3 <;>
        rcases Kind.eq_of_isB (hB i hi (by omega)) with h4 | h4 <;> rw [h3, h4] at h2
      · rw [h3, ← h1, h4]
      · exact h2.elim
      · exact h2.elim
      · rw [h3, ← h1, h4]
  rcases Kind.eq_of_isB (hB u le_rfl huv) with h1 | h1
  · exact Or.inl fun i hi hiv => (key i hi hiv).trans h1
  · exact Or.inr fun i hi hiv => (key i hi hiv).trans h1

/-- A run of B edges does not join two positions of marks. -/
theorem no_run {u v : ℕ} (huv : u < v) (hv : v ≤ l) (hB : ∀ i, u ≤ i → i < v → (k i).isB = true) (hu : AtMark (Z u))
    (hv' : AtMark (Z v)) : False := by
  rcases h.direction huv hv hB with h1 | h1
  · refine (h.ne u (by omega)).1 (refR_no_run (x := fun i => Z (u + i)) (l := v - u) (by omega) (fun i hi => ?_) (fun i hi => ?_)
      hu ?_)
    · exact (h.up (u + i) (by omega) (h1 _ (by omega) (by omega))).1
    · exact (h.up (u + i) (by omega) (h1 _ (by omega) (by omega))).2
    · rwa [Nat.add_sub_cancel' huv.le]
  · have h2 := refR_no_run (x := fun i => Z (v - i)) (l := v - u) (by omega) (fun i hi => ?_) (fun i hi => ?_) hv'
      (by rwa [Nat.sub_sub_self huv.le])
    · have h3 := (h.ne (v - 1) (by omega)).2
      rw [Nat.sub_add_cancel (by omega)] at h3
      exact h3 h2
    · have h3 := (h.down (v - (i + 1)) (by omega) (h1 _ (by omega) (by omega))).1
      rwa [show v - (i + 1) + 1 = v - i by omega] at h3
    · exact (h.down (v - (i + 1)) (by omega) (h1 _ (by omega) (by omega))).2

/-- Five consecutive steps contain a C edge. -/
theorem no_five {u : ℕ} (hu : u + 5 ≤ l) : ∃ i, u ≤ i ∧ i < u + 5 ∧ (k i).isB = false := by
  by_contra hcon
  push Not at hcon
  have hB : ∀ i, u ≤ i → i < u + 5 → (k i).isB = true := fun i h1 h2 => by
    have := hcon i h1 h2
    revert this
    cases (k i).isB <;> simp
  rcases h.direction (by omega) hu hB with h1 | h1
  · refine (h.ne u (by omega)).1 (refR_no_five (x := fun i => Z (u + i)) (fun i hi => ?_) fun i hi => ?_)
    · exact (h.up (u + i) (by omega) (h1 _ (by omega) (by omega))).1
    · exact (h.up (u + i) (by omega) (h1 _ (by omega) (by omega))).2
  · refine (h.ne (u + 4) (by omega)).2 (refR_no_five (x := fun i => Z (u + 5 - i)) (fun i hi => ?_) fun i hi => ?_)
    · have h3 := (h.down (u + 5 - (i + 1)) (by omega) (h1 _ (by omega) (by omega))).1
      rwa [show u + 5 - (i + 1) + 1 = u + 5 - i by omega] at h3
    · exact (h.down (u + 5 - (i + 1)) (by omega) (h1 _ (by omega) (by omega))).2

/-- **A stretch of C edges between two B edges** is at the position of a mark. -/
theorem pin {p q : ℕ} (hpq : p + 1 < q) (hq : q < l) (hp : (k p).isB = true) (hqB : (k q).isB = true)
    (hc : ∀ i, p < i → i < q → (k i).isB = false) : AtMark (Z (p + 1)) := by
  have hconst : ∀ i, p + 1 ≤ i → i ≤ q → Z i = Z (p + 1) := fun i h1 h2 =>
    h.const h1 (by omega) fun j h3 h4 => hc j (by omega) (by omega)
  have hbwd : ∀ n, p + 1 + n < q → (∃ c, k (p + 1 + n) = .bwd c) → AtMark (Z (p + 1)) := by
    intro n
    induction n with
    | zero =>
      rintro h1 ⟨c, h2⟩
      exact h.pin_start p (by omega) hp c h2
    | succ n ih =>
      rintro h1 ⟨c, h2⟩
      rcases Kind.eq_of_not_isB (hc (p + 1 + n) (by omega) (by omega)) with ⟨c', h3⟩ | h3
      · have h4 := h.pin_turn (p + 1 + n) (by omega) c' h3 (hc _ (by omega) (by omega)) (by
          rw [show p + 1 + n + 1 = p + 1 + (n + 1) by omega, h2]
          simp)
        rwa [hconst _ (by omega) (by omega)] at h4
      · exact ih (by omega) h3
  rcases Kind.eq_of_not_isB (hc (q - 1) (by omega) (by omega)) with ⟨c, h1⟩ | h1
  · have h2 := h.pin_end (q - 1) (by omega) c h1 (by rwa [Nat.sub_add_cancel (by omega)])
    rwa [hconst _ (by omega) (by omega)] at h2
  · refine hbwd (q - 1 - (p + 1)) (by omega) ?_
    rwa [show p + 1 + (q - 1 - (p + 1)) = q - 1 by omega]

/-- **Two positions of marks have no B edge between them.** -/
theorem no_B_between {u v : ℕ} (hv : v ≤ l) (hu : AtMark (Z u)) (hv' : AtMark (Z v))
    (hB : ∃ i, u ≤ i ∧ i < v ∧ (k i).isB = true) : False := by
  classical
  -- the first B edge
  obtain ⟨p, ⟨hp1, hp2, hp3⟩, hpmin⟩ : ∃ p, (u ≤ p ∧ p < v ∧ (k p).isB = true) ∧ ∀ i, u ≤ i → i < p → (k i).isB = false := by
    refine ⟨Nat.find hB, Nat.find_spec hB, fun i h1 h2 => ?_⟩
    have h3 := Nat.find_min hB h2
    have h4 := (Nat.find_spec hB).2.1
    by_contra h5
    exact h3 ⟨h1, by omega, by simpa using h5⟩
  have hZp : Z p = Z u := h.const hp1 (by omega) hpmin
  -- the end of the run of B edges
  have hex : ∃ c, p < c ∧ c ≤ v ∧ (c = v ∨ (k c).isB = false) := ⟨v, hp2, le_rfl, Or.inl rfl⟩
  obtain ⟨c, ⟨hc1, hc2, hc3⟩, hcmin⟩ : ∃ c, (p < c ∧ c ≤ v ∧ (c = v ∨ (k c).isB = false)) ∧
      ∀ i, p ≤ i → i < c → (k i).isB = true := by
    refine ⟨Nat.find hex, Nat.find_spec hex, fun i h1 h2 => ?_⟩
    rcases h1.eq_or_lt with rfl | h1
    · exact hp3
    have h3 := Nat.find_min hex h2
    have h4 := (Nat.find_spec hex).2.1
    by_contra h5
    exact h3 ⟨h1, by omega, Or.inr (by simpa using h5)⟩
  refine h.no_run hc1 (by omega) hcmin (hZp ▸ hu) ?_
  rcases hc3 with rfl | hc3
  · exact hv'
  by_cases hB' : ∃ q, c < q ∧ q < v ∧ (k q).isB = true
  · obtain ⟨q, ⟨hq1, hq2, hq3⟩, hqmin⟩ : ∃ q, (c < q ∧ q < v ∧ (k q).isB = true) ∧ ∀ i, c < i → i < q → (k i).isB = false := by
      refine ⟨Nat.find hB', Nat.find_spec hB', fun i h1 h2 => ?_⟩
      have h3 := Nat.find_min hB' h2
      have h4 := (Nat.find_spec hB').2.1
      by_contra h5
      exact h3 ⟨h1, by omega, by simpa using h5⟩
    have h1 := h.pin (p := c - 1) (q := q) (by omega) (by omega) (hcmin _ (by omega) (by omega)) hq3 fun i h1 h2 => by
      rcases (show c ≤ i by omega).eq_or_lt with rfl | h3
      · exact hc3
      · exact hqmin i h3 h2
    rwa [Nat.sub_add_cancel (by omega)] at h1
  · push Not at hB'
    rw [← h.const hc2 hv fun i h1 h2 => ?_]
    · exact hv'
    · rcases h1.eq_or_lt with rfl | h3
      · exact hc3
      · simpa using hB' i h3 h2

/-- Along C edges a step against its direction is followed by such steps only. -/
theorem bwd_of_bwd {u v : ℕ} (hv : v ≤ l) (hc : ∀ i, u ≤ i → i < v → (k i).isB = false) (hu : ∃ c, k u = .bwd c) :
    ∀ i, u ≤ i → i < v → ∃ c, k i = .bwd c := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => intro _; exact hu
  | succ i hi ih =>
    intro hiv
    obtain ⟨c, h1⟩ := ih (by omega)
    rcases Kind.eq_of_not_isB (hc (i + 1) (by omega) hiv) with ⟨c', h2⟩ | h2
    · have h3 := h.next i (by omega)
      rw [h1, h2] at h3
      exact h3.elim
    · exact h2

/-- Among 47 consecutive steps there is a B edge. -/
theorem exists_B {u : ℕ} (hu : u + 47 ≤ l) : ∃ i, u ≤ i ∧ i < u + 47 ∧ (k i).isB = true := by
  classical
  by_contra hcon
  push Not at hcon
  have hc : ∀ i, u ≤ i → i < u + 47 → (k i).isB = false := fun i h1 h2 => by simpa using hcon i h1 h2
  by_cases h1 : ∃ i, u ≤ i ∧ i < u + 24 ∧ ∃ c, k i = .bwd c
  · obtain ⟨i, h2, h3, h4⟩ := h1
    have h5 := h.bwd_of_bwd (u := i) (v := u + 47) hu (fun j h6 h7 => hc j (by omega) h7) h4
    exact (h.short i (by omega)).2 fun j hj => h5 (i + j) (by omega) (by omega)
  · refine (h.short u (by omega)).1 fun j hj => ?_
    rcases Kind.eq_of_not_isB (hc (u + j) (by omega) (by omega)) with h2 | h2
    · exact h2
    · exact absurd ⟨u + j, by omega, by omega, h2⟩ h1

/-- **Walks are short.** -/
theorem length_lt : l < 147 := by
  classical
  by_contra hcon
  rw [not_lt] at hcon
  have next_B : ∀ u, u + 47 ≤ l → ∃ q, u ≤ q ∧ q < u + 47 ∧ (k q).isB = true ∧ ∀ i, u ≤ i → i < q → (k i).isB = false := by
    intro u hu
    have hex := h.exists_B hu
    refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2.1, (Nat.find_spec hex).2.2, fun i h1 h2 => ?_⟩
    have h3 := Nat.find_min hex h2
    have h4 := (Nat.find_spec hex).2.1
    by_contra h5
    exact h3 ⟨h1, by omega, by simpa using h5⟩
  have next_C : ∀ u, u + 5 ≤ l → ∃ q, u ≤ q ∧ q < u + 5 ∧ (k q).isB = false ∧ ∀ i, u ≤ i → i < q → (k i).isB = true := by
    intro u hu
    have hex := h.no_five hu
    refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2.1, (Nat.find_spec hex).2.2, fun i h1 h2 => ?_⟩
    have h3 := Nat.find_min hex h2
    have h4 := (Nat.find_spec hex).2.1
    by_contra h5
    exact h3 ⟨h1, by omega, by simpa using h5⟩
  -- the start of a stretch of C edges between two B edges
  have key : ∀ u, u + 51 ≤ l → (k u).isB = true → ∃ c q, u < c ∧ c < q ∧ q < u + 51 ∧ (k q).isB = true ∧ AtMark (Z c) := by
    intro u hu huB
    obtain ⟨c, h1, h2, h3, h4⟩ := next_C u (by omega)
    have huc : u < c := by
      rcases h1.eq_or_lt with rfl | h5
      · rw [huB] at h3
        exact absurd h3 (by simp)
      · exact h5
    obtain ⟨q, h5, h6, h7, h8⟩ := next_B c (by omega)
    have hcq : c < q := by
      rcases h5.eq_or_lt with rfl | h9
      · rw [h7] at h3
        exact absurd h3 (by simp)
      · exact h9
    have h9 := h.pin (p := c - 1) (q := q) (by omega) (by omega) (h4 _ (by omega) (by omega)) h7 fun i h10 h11 =>
      h8 i (by omega) h11
    rw [Nat.sub_add_cancel (by omega)] at h9
    exact ⟨c, q, huc, hcq, by omega, h7, h9⟩
  obtain ⟨p, -, hp1, hp2, -⟩ := next_B 0 (by omega)
  obtain ⟨c, q, h1, h2, h3, h4, h5⟩ := key p (by omega) hp2
  obtain ⟨c', q', h6, h7, h8, h9, h10⟩ := key q (by omega) h4
  exact h.no_B_between (u := c) (v := c') (by omega) h5 h10 ⟨q, h2.le, h6, h4⟩

end MacroWalk

end Paper4
