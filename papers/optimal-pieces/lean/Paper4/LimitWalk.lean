import Paper4.Phase

/-!
# Paper 4: walks of forced choices near the sphere (Sections 11.3 and 11.4)

In the limit a walk of forced choices runs along rotations of one point `x` of the sphere about one axis. Its vertex `k` has the
position `x` turned back by `A k`. The colors are the rows, and later rows turn faster. We bound the length of such walks and show
that they do not join two marks. The proof uses only what the limit tells about single edges and marks.
-/

namespace Paper4

open Real Set

variable {m : ℕ}

/-- **A walk in the limit.** Step `k` has the color `c k`. It goes forward from a target to its second source if `fwd k`, and it
turns by `2 γ` or `γ`. The statement `sh i k` says that the vertex `k` is shallow in row `i`. -/
structure IsLimitWalk (l : ℕ) (c : ℕ → Fin m) (fwd big : ℕ → Bool) (x : EuclideanSpace ℝ (Fin 3)) (A : ℕ → ℝ) (γ φ : Fin m → ℝ)
    (sh : Fin m → ℕ → Prop) : Prop where
  x_ne : x ≠ 0
  step : ∀ k < l, A (k + 1) = A k + cond (fwd k) 1 (-1) * (cond (big k) 2 1 * γ (c k))
  shallow : ∀ k < l, ∀ i < c k, sh i k ∧ sh i (k + 1)
  pin_fwd : ∀ k < l, fwd k = true → sh (c k) (k + 1) → wave x (φ (c k) + A k) = 0 ∧ dwave x (φ (c k) + A k) ≤ 0
  pin_bwd : ∀ k < l, fwd k = false → sh (c k) k → wave x (φ (c k) + A (k + 1)) = 0 ∧ dwave x (φ (c k) + A (k + 1)) ≤ 0
  meet : ∀ k, k + 1 < l → c (k + 1) = c k → fwd k = true → fwd (k + 1) = false →
    0 ≤ wave x (φ (c k) + A (k + 1) - 2 * γ (c k)) ∧ wave x (φ (c k) + A (k + 1) - γ (c k)) ≤ 0
  turn : ∀ k, k + 1 < l → c (k + 1) = c k → fwd k = false → fwd (k + 1) = false
  run : ∀ u, u + 17 ≤ l → ¬∀ j < 17, c (u + j) = c u ∧ fwd (u + j) = fwd u

/-- A mark of color `i` at the vertex `k`, in the limit. No step of the same color starts or ends there. -/
structure IsLimitMark (l : ℕ) (c : ℕ → Fin m) (x : EuclideanSpace ℝ (Fin 3)) (A : ℕ → ℝ) (φ : Fin m → ℝ)
    (sh : Fin m → ℕ → Prop) (i : Fin m) (k : ℕ) : Prop where
  pin : wave x (φ i + A k) = 0 ∧ dwave x (φ i + A k) ≤ 0
  shallow : ∀ i' < i, sh i' k
  next : k < l → c k ≠ i
  prev : ∀ k', k' + 1 = k → k' < l → c k' ≠ i

/-- **The reference angles.** Each row turns much faster than the earlier ones, and all together turn less than the distance of
the phases `φ`. -/
structure Angles (m W : ℕ) (γ φ : Fin m → ℝ) : Prop where
  pos : ∀ i, 0 < γ i
  low : ∀ p, ∀ i < p, (2 * W + 4) * γ i < γ p
  top : ∀ i, (2 * W + 4) * γ i < 2 * π / m
  phase : ∀ i, φ i = 2 * π / m * (i : ℕ)

/-- The phase of the vertex `k` is at most `e` away from `φ i`. -/
def Pin (x : EuclideanSpace ℝ (Fin 3)) (A : ℕ → ℝ) (φ : Fin m → ℝ) (e : ℝ) (i : Fin m) (k : ℕ) : Prop :=
  ∃ z, |z - (φ i + A k)| ≤ e ∧ wave x z = 0 ∧ dwave x z ≤ 0

variable {l W : ℕ} {c : ℕ → Fin m} {fwd big : ℕ → Bool} {x : EuclideanSpace ℝ (Fin 3)} {A : ℕ → ℝ} {γ φ : Fin m → ℝ}
  {sh : Fin m → ℕ → Prop}

theorem Pin.mono {e e' : ℝ} (h : e ≤ e') {i : Fin m} {k : ℕ} (hp : Pin x A φ e i k) : Pin x A φ e' i k := by
  obtain ⟨z, hz, h1⟩ := hp
  exact ⟨z, hz.trans h, h1⟩

theorem Pin.of_exact {e : ℝ} (he : 0 ≤ e) {i : Fin m} {k : ℕ} (h : wave x (φ i + A k) = 0 ∧ dwave x (φ i + A k) ≤ 0) :
    Pin x A φ e i k := ⟨_, by rwa [sub_self, abs_zero], h⟩

theorem Angles.unit_pos (ha : Angles m W γ φ) (i : Fin m) : 0 < 2 * π / m := by
  have h1 := ha.top i
  have h2 := ha.pos i
  have h3 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have h4 : 0 < (2 * (W : ℝ) + 4) * γ i := by positivity
  linarith

theorem Angles.lt_two_pi (ha : Angles m W γ φ) (i : Fin m) : 4 * γ i < 2 * π := by
  have hm : (1 : ℝ) ≤ m := by
    have := i.pos
    exact_mod_cast this
  have h1 := ha.top i
  have h2 := ha.pos i
  have h3 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have h4 : 2 * π / m ≤ 2 * π := div_le_self (by positivity) hm
  nlinarith

/-- **Pins separate the colors.** Two pins at vertices with close positions have the same color. -/
theorem pin_sep (hx : x ≠ 0) (ha : Angles m W γ φ) {e e' : ℝ} {i j : Fin m} {k k' : ℕ} (h1 : Pin x A φ e i k)
    (h2 : Pin x A φ e' j k') (hd : |A k - A k'| + e + e' < 2 * π / m) : i = j ∧ |A k - A k'| ≤ e + e' := by
  obtain ⟨z, hz, hz0, hz1⟩ := h1
  obtain ⟨z', hz', hz0', hz1'⟩ := h2
  obtain ⟨n, hn⟩ := phase_unique hx hz0 hz1 hz0' hz1'
  have hm : (0 : ℝ) < m := by
    have := i.pos
    exact_mod_cast this
  have hu := ha.unit_pos i
  -- the difference of the phases is a multiple of `2π / m`
  set I : ℤ := (i : ℤ) - (j : ℤ) + n * m with hI
  have h3 : (I : ℝ) * (2 * π / m) = (z' - (φ j + A k')) - (z - (φ i + A k)) - (A k - A k') := by
    have h4 : (2 * π / m) * m = 2 * π := div_mul_cancel₀ _ hm.ne'
    rw [hI, ha.phase i, ha.phase j]
    push_cast
    linear_combination n * h4 - hn
  have h4 : |(I : ℝ) * (2 * π / m)| ≤ |A k - A k'| + e + e' := by
    rw [h3]
    calc _ ≤ |(z' - (φ j + A k')) - (z - (φ i + A k))| + |A k - A k'| := abs_sub _ _
      _ ≤ |z' - (φ j + A k')| + |z - (φ i + A k)| + |A k - A k'| := add_le_add_left (abs_sub _ _) _
      _ ≤ _ := by linarith
  have h5 : I = 0 := by
    by_contra h5
    have h6 : (1 : ℝ) ≤ |(I : ℝ)| := by exact_mod_cast Int.one_le_abs h5
    rw [abs_mul, abs_of_pos hu] at h4
    nlinarith
  have hij : i = j := by
    have hi := i.is_lt
    have hj := j.is_lt
    have h6 : n = 0 := by
      by_contra h7
      rcases lt_or_gt_of_ne h7 with h8 | h8
      · have h9 : n * m ≤ -1 * m := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      · have h9 : 1 * (m : ℤ) ≤ n * m := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
    rw [h6, zero_mul, add_zero] at hI
    exact Fin.ext (by omega)
  refine ⟨hij, ?_⟩
  rw [h5, Int.cast_zero, zero_mul] at h3
  have h6 : A k - A k' = (z' - (φ j + A k')) - (z - (φ i + A k)) := by linarith
  rw [h6]
  exact (abs_sub _ _).trans (by linarith)

/-- **A pin in a block.** Between two vertices that are shallow in row `i`, let all steps have colors at least `i`, and one of them
the color `i`. Then some vertex in between has a phase close to `φ i`. -/
theorem IsLimitWalk.exists_pin (h : IsLimitWalk l c fwd big x A γ φ sh) (ha : Angles m W γ φ) (i : Fin m) (n : ℕ) :
    ∀ u v, v = u + n → v ≤ l → sh i u → sh i v → (∀ k, u ≤ k → k < v → i ≤ c k) → (∃ k, u ≤ k ∧ k < v ∧ c k = i) →
      ∃ k, u ≤ k ∧ k ≤ v ∧ Pin x A φ (2 * γ i) i k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro u v hv hvl hu hv' hge ⟨k₀, hk₀u, hk₀v, hk₀⟩
    have hγ := ha.pos i
    by_cases hall : ∀ k, u ≤ k → k < v → c k = i
    · by_cases hlast : fwd (v - 1) = true
      · -- the last step goes forward
        have h1 := hall (v - 1) (by omega) (by omega)
        have h2 := h.pin_fwd (v - 1) (by omega) hlast (by rwa [h1, Nat.sub_add_cancel (by omega)])
        rw [h1] at h2
        exact ⟨v - 1, by omega, by omega, Pin.of_exact (by positivity) h2⟩
      by_cases hfirst : fwd u = false
      · -- the first step goes backward
        have h1 := hall u le_rfl (by omega)
        have h2 := h.pin_bwd u (by omega) hfirst (by rwa [h1])
        rw [h1] at h2
        exact ⟨u + 1, by omega, by omega, Pin.of_exact (by positivity) h2⟩
      · -- the direction changes in between
        have hex : ∃ j, u ≤ j ∧ j < v ∧ fwd j = false := ⟨v - 1, by omega, by omega, by simpa using hlast⟩
        obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
        have hmin := fun j (hj : j < Nat.find hex) => Nat.find_min hex hj
        generalize Nat.find hex = j at h1 h2 h3 hmin
        have hju : j ≠ u := by
          rintro rfl
          exact hfirst h3
        obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have h4 : fwd j = true := by
          have h5 := hmin j (Nat.lt_succ_self j)
          by_contra h6
          exact h5 ⟨by omega, by omega, by simpa using h6⟩
        have h5 := hall j (by omega) (by omega)
        obtain ⟨h6, h7⟩ := h.meet j (by omega) ((hall (j + 1) (by omega) h2).trans h5.symm) h4 h3
        rw [h5] at h6 h7
        obtain ⟨z, hz, hz0, hz1⟩ := exists_descending_zero (by linarith) h6 h7
        refine ⟨j + 1, by omega, by omega, z, ?_, hz0, hz1⟩
        rw [abs_le]
        constructor <;> linarith [hz.1, hz.2]
    · -- split at a step of a larger color
      push Not at hall
      obtain ⟨k₁, hk₁u, hk₁v, hk₁⟩ := hall
      have hs := h.shallow k₁ (by omega) i (lt_of_le_of_ne (hge k₁ hk₁u hk₁v) (Ne.symm hk₁))
      rcases Nat.lt_trichotomy k₀ k₁ with h2 | h2 | h2
      · obtain ⟨k, h3, h4, h5⟩ := ih (k₁ - u) (by omega) u k₁ (by omega) (by omega) hu hs.1
          (fun k hk hk' => hge k hk (by omega)) ⟨k₀, hk₀u, h2, hk₀⟩
        exact ⟨k, h3, by omega, h5⟩
      · exact absurd (h2 ▸ hk₀) hk₁
      · obtain ⟨k, h3, h4, h5⟩ := ih (v - (k₁ + 1)) (by omega) (k₁ + 1) v (by omega) hvl hs.2 hv'
          (fun k hk hk' => hge k (by omega) hk') ⟨k₀, by omega, hk₀v, hk₀⟩
        exact ⟨k, by omega, h4, h5⟩

/-- A block between two vertices that are shallow in all rows before `p` contains a pin if one of its colors comes before `p`. -/
theorem IsLimitWalk.exists_low_pin (h : IsLimitWalk l c fwd big x A γ φ sh) (ha : Angles m W γ φ) (p : Fin m) {u v : ℕ}
    (hvl : v ≤ l) (hu : ∀ i < p, sh i u) (hv : ∀ i < p, sh i v) (hlow : ∃ k, u ≤ k ∧ k < v ∧ c k < p) :
    ∃ k i, u ≤ k ∧ k ≤ v ∧ i < p ∧ Pin x A φ (γ p / (W + 2)) i k := by
  obtain ⟨k₀, hk₀u, hk₀v, hk₀⟩ := hlow
  obtain ⟨k₁, hk₁, hmin⟩ := Finset.exists_min_image (Finset.Ico u v) c ⟨k₀, Finset.mem_Ico.2 ⟨hk₀u, hk₀v⟩⟩
  rw [Finset.mem_Ico] at hk₁
  have hlt : c k₁ < p := (hmin k₀ (Finset.mem_Ico.2 ⟨hk₀u, hk₀v⟩)).trans_lt hk₀
  obtain ⟨k, h1, h2, h3⟩ := h.exists_pin ha (c k₁) (v - u) u v (by omega) hvl (hu _ hlt) (hv _ hlt)
    (fun k hk hk' => hmin k (Finset.mem_Ico.2 ⟨hk, hk'⟩)) ⟨k₁, hk₁.1, hk₁.2, rfl⟩
  refine ⟨k, c k₁, h1, h2, hlt, h3.mono ?_⟩
  have h4 := ha.low p (c k₁) hlt
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- The size of one step. -/
theorem IsLimitWalk.abs_step (h : IsLimitWalk l c fwd big x A γ φ sh) (ha : Angles m W γ φ) {k : ℕ} (hk : k < l) :
    |A (k + 1) - A k| ≤ 2 * γ (c k) := by
  have hγ := ha.pos (c k)
  rw [h.step k hk, add_sub_cancel_left]
  cases fwd k <;> cases big k <;> simp only [cond_true, cond_false] <;> rw [abs_le] <;> constructor <;> linarith

/-- All vertices have close positions. -/
theorem IsLimitWalk.abs_sub_le (h : IsLimitWalk l c fwd big x A γ φ sh) (ha : Angles m W γ φ) {u v : ℕ} (huv : u ≤ v) (hv : v ≤ l) :
    |A u - A v| ≤ (v - u : ℝ) * (2 * π / m / (W + 2)) := by
  induction v, huv using Nat.le_induction with
  | base => simp
  | succ v huv ih =>
    have h1 := ih (by omega)
    have h2 := h.abs_step ha (show v < l by omega)
    have h3 : 2 * γ (c v) ≤ 2 * π / m / (W + 2) := by
      rw [le_div_iff₀ (by positivity)]
      have := ha.top (c v)
      nlinarith
    push_cast
    calc |A u - A (v + 1)| ≤ |A u - A v| + |A (v + 1) - A v| := by
          rw [show A u - A (v + 1) = (A u - A v) - (A (v + 1) - A v) by ring]
          exact abs_sub _ _
      _ ≤ (v + 1 - u : ℝ) * (2 * π / m / (W + 2)) := by linarith

/-- Steps in one direction of a fast color cannot be undone by slower ones. -/
theorem advance {B : ℕ → ℝ} {E e : ℝ} (hE : 0 ≤ E) (he : 0 ≤ e) {u : ℕ} (q : ℕ → Prop) (n : ℕ)
    (hq : ∀ k, u ≤ k → k < u + n → q k → E ≤ B (k + 1) - B k) (hq' : ∀ k, u ≤ k → k < u + n → ¬q k → -e ≤ B (k + 1) - B k) :
    -(n * e) ≤ B (u + n) - B u ∧ ((∃ k, u ≤ k ∧ k < u + n ∧ q k) → E - n * e + e ≤ B (u + n) - B u) := by
  induction n with
  | zero => exact ⟨by simp, fun ⟨k, h1, h2, _⟩ => absurd h2 (by omega)⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (fun k hk hk' => hq k hk (by omega)) fun k hk hk' => hq' k hk (by omega)
    have h3 : u + (n + 1) = u + n + 1 := by omega
    rw [h3]
    push_cast
    by_cases hn : q (u + n)
    · have h4 := hq (u + n) (by omega) (by omega) hn
      exact ⟨by linarith, fun _ => by linarith⟩
    · have h4 := hq' (u + n) (by omega) (by omega) hn
      refine ⟨by linarith, fun ⟨k, h5, h6, h7⟩ => ?_⟩
      have h8 : k ≠ u + n := fun e => hn (e ▸ h7)
      have := h2 ⟨k, h5, by omega, h7⟩
      linarith

/-- **No fast step between two pins.** Let all colors between two vertices be at most `p`, and let the phases of the two vertices be
close to `φ i` and `φ j` for some `i, j ≠ p`. Then there is no step of color `p` in between. -/
theorem IsLimitWalk.no_pins_around (h : IsLimitWalk l c fwd big x A γ φ sh) (ha : Angles m W γ φ) (hW : l ≤ W) (p : Fin m) (n : ℕ) :
    ∀ k₁ k₂, k₂ = k₁ + n → k₂ ≤ l → (∀ k, k₁ ≤ k → k < k₂ → c k ≤ p) → (∃ k, k₁ ≤ k ∧ k < k₂ ∧ c k = p) →
      ∀ i j, i ≠ p → j ≠ p → Pin x A φ (γ p / (W + 2)) i k₁ → Pin x A φ (γ p / (W + 2)) j k₂ → False := by
  classical
  have hγ := ha.pos p
  have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  set e := γ p / (W + 2) with he
  have he0 : 0 < e := by positivity
  have hep : e * (W + 2) = γ p := div_mul_cancel₀ _ (by positivity)
  set T := 2 * π / m / (W + 2) with hT
  have hTp : T * (W + 2) = 2 * π / m := div_mul_cancel₀ _ (by positivity)
  have hγT : 2 * γ p < T := by
    rw [hT, lt_div_iff₀ (by positivity)]
    have := ha.top p
    linarith
  have heT : 4 * e ≤ T := by nlinarith
  have hdist : ∀ u v, u ≤ v → v ≤ l → |A u - A v| ≤ W * T := fun u v huv hv => by
    refine (h.abs_sub_le ha huv hv).trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    have h1 : (v : ℝ) ≤ W := by exact_mod_cast hv.trans hW
    have h2 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
    linarith
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro k₁ k₂ hk hkl hle ⟨k₀, hk₀, hk₀', hc₀⟩ i j hi hj hpi hpj
    by_cases hsw : ∃ d s, k₁ ≤ s ∧ s + d < k₂ ∧ c s = p ∧ c (s + d) = p ∧ fwd s ≠ fwd (s + d)
    · -- two steps of color `p` with different directions, as close as possible
      obtain ⟨s, hs, hs', hcs, hcs', hne⟩ := Nat.find_spec hsw
      have hmin := fun d (hd : d < Nat.find hsw) => Nat.find_min hsw hd
      generalize Nat.find hsw = d at hs' hcs' hne hmin
      have hd0 : d ≠ 0 := by
        rintro rfl
        exact hne rfl
      have hbetween : ∀ k, s < k → k < s + d → c k < p := by
        intro k h1 h2
        refine lt_of_le_of_ne (hle k (by omega) (by omega)) fun h3 => ?_
        by_cases h4 : fwd s = fwd k
        · refine hmin (s + d - k) (by omega) ⟨k, by omega, by omega, h3, ?_, ?_⟩
          · rwa [Nat.add_sub_cancel' h2.le]
          · rwa [Nat.add_sub_cancel' h2.le, ← h4]
        · refine hmin (k - s) (by omega) ⟨s, hs, by omega, hcs, ?_, ?_⟩
          · rwa [Nat.add_sub_cancel' h1.le]
          · rwa [Nat.add_sub_cancel' h1.le]
      rcases Nat.lt_or_ge 1 d with h1 | h1
      · -- a block of slower colors in between contains a pin
        obtain ⟨k₃, i₃, h2, h3, h4, h5⟩ := h.exists_low_pin ha p (u := s + 1) (v := s + d) (by omega)
          (fun i hi => (h.shallow s (by omega) i (hcs ▸ hi)).2) (fun i hi => (h.shallow (s + d) (by omega) i (hcs' ▸ hi)).1)
          ⟨s + 1, le_rfl, by omega, hbetween _ (by omega) (by omega)⟩
        exact ih (k₃ - k₁) (by omega) k₁ k₃ (by omega) (by omega) (fun k hk hk' => hle k hk (by omega))
          ⟨s, hs, by omega, hcs⟩ i i₃ hi h4.ne hpi h5
      · -- two adjacent steps
        obtain rfl : d = 1 := by omega
        rcases hf : fwd s with _ | _
        · have h2 := h.turn s (by omega) (hcs'.trans hcs.symm) hf
          exact hne (hf.trans h2.symm)
        · have h2 : fwd (s + 1) = false := by
            rw [hf] at hne
            simpa using hne.symm
          obtain ⟨h3, h4⟩ := h.meet s (by omega) (hcs'.trans hcs.symm) hf h2
          rw [hcs] at h3 h4
          obtain ⟨z, hz, hz0, hz1⟩ := exists_descending_zero (by linarith) h3 h4
          have h6 : Pin x A φ (2 * γ p) p (s + 1) := by
            refine ⟨z, ?_, hz0, hz1⟩
            rw [abs_le]
            constructor <;> linarith [hz.1, hz.2]
          have h7 := hdist k₁ (s + 1) (by omega) (by omega)
          exact hi (pin_sep h.x_ne ha hpi h6 (by nlinarith)).1
    · -- all steps of color `p` go in the same direction
      push Not at hsw
      have hsame : ∀ k, k₁ ≤ k → k < k₂ → c k = p → fwd k = fwd k₀ := by
        intro k h1 h2 h3
        rcases le_total k k₀ with h4 | h4
        · have := hsw (k₀ - k) k h1 (by omega) h3 (by rwa [Nat.add_sub_cancel' h4])
          rwa [Nat.add_sub_cancel' h4] at this
        · have := hsw (k - k₀) k₀ hk₀ (by omega) hc₀ (by rwa [Nat.add_sub_cancel' h4])
          rw [Nat.add_sub_cancel' h4] at this
          exact this.symm
      have hslow : ∀ k, k₁ ≤ k → k < k₂ → c k ≠ p → |A (k + 1) - A k| ≤ e := by
        intro k h1 h2 h3
        refine (h.abs_step ha (by omega)).trans ?_
        have h4 := ha.low p (c k) (lt_of_le_of_ne (hle k h1 h2) h3)
        rw [he, le_div_iff₀ (by positivity)]
        linarith
      have hsep := (pin_sep h.x_ne ha hpi hpj (by
        have := hdist k₁ k₂ (by omega) hkl
        nlinarith)).2
      have hnW : (n : ℝ) ≤ W := by exact_mod_cast (show n ≤ W by omega)
      rcases hf : fwd k₀ with _ | _
      · obtain ⟨-, h1⟩ := advance (B := fun k => -A k) hγ.le he0.le (u := k₁) (fun k => c k = p) n
          (fun k h1 h2 h3 => by
            have h4 := h.step k (by omega)
            rw [hsame k h1 (by omega) h3, hf, h3] at h4
            rcases hb : big k with _ | _ <;> rw [hb] at h4 <;> simp only [cond_true, cond_false] at h4 <;> linarith)
          (fun k h1 h2 h3 => by
            have h4 := abs_le.1 (hslow k h1 (by omega) h3)
            linarith)
        have h2 := h1 ⟨k₀, hk₀, by omega, hc₀⟩
        rw [← hk] at h2
        have h3 := abs_le.1 hsep
        nlinarith
      · obtain ⟨-, h1⟩ := advance (B := A) hγ.le he0.le (u := k₁) (fun k => c k = p) n
          (fun k h1 h2 h3 => by
            have h4 := h.step k (by omega)
            rw [hsame k h1 (by omega) h3, hf, h3] at h4
            rcases hb : big k with _ | _ <;> rw [hb] at h4 <;> simp only [cond_true, cond_false] at h4 <;> linarith)
          (fun k h1 h2 h3 => by
            have h4 := abs_le.1 (hslow k h1 (by omega) h3)
            linarith)
        have h2 := h1 ⟨k₀, hk₀, by omega, hc₀⟩
        rw [← hk] at h2
        have h3 := abs_le.1 hsep
        nlinarith

/-- The bound for the length of a walk with `p` colors. -/
def walkBound : ℕ → ℕ
  | 0 => 0
  | p + 1 => 3 * walkBound p + 64

/-- **Walks are short.** -/
theorem IsLimitWalk.length_le (h : IsLimitWalk l c fwd big x A γ φ sh) (ha : Angles m W γ φ) (hW : l ≤ W) (p : ℕ) :
    p ≤ m → ∀ u v, u ≤ v → v ≤ l → (∀ k, u ≤ k → k < v → (c k : ℕ) < p) → v - u ≤ walkBound p := by
  induction p with
  | zero =>
    intro _ u v huv _ hc
    by_contra hcon
    exact absurd (hc u le_rfl (by omega)) (Nat.not_lt_zero _)
  | succ p ih =>
    intro hp u v huv hvl hc
    by_contra hcon
    rw [walkBound] at hcon
    have ih' := ih (by omega)
    set D := walkBound p
    let P : Fin m := ⟨p, by omega⟩
    have hcP : ∀ k, u ≤ k → k < v → c k ≤ P := fun k h1 h2 => Fin.le_def.2 (Nat.lt_succ_iff.1 (hc k h1 h2))
    -- every window of length `D + 1` contains a step of color `p`
    have hfind : ∀ u', u ≤ u' → u' + D + 1 ≤ v → ∃ s, u' ≤ s ∧ s < u' + D + 1 ∧ c s = P := by
      intro u' h1 h2
      by_contra h3
      push Not at h3
      have h4 := ih' u' (u' + D + 1) (by omega) (by omega) fun k hk hk' =>
        Fin.lt_def.1 (lt_of_le_of_ne (hcP k (by omega) (by omega)) (h3 k hk hk'))
      omega
    -- every window of length `33` contains another color
    have hfind' : ∀ s, u ≤ s → s + 33 ≤ v → ∃ s', s ≤ s' ∧ s' < s + 33 ∧ c s' < P := by
      intro s h1 h2
      by_contra h3
      have h4 : ∀ k, s ≤ k → k < s + 33 → c k = P := fun k hk hk' => by
        by_contra h5
        exact h3 ⟨k, hk, hk', lt_of_le_of_ne (hcP k (by omega) (by omega)) h5⟩
      have hpers : ∀ n k, s ≤ k → k + n < s + 33 → fwd k = false → fwd (k + n) = false := by
        intro n
        induction n with
        | zero => intro k _ _ h5; exact h5
        | succ n ihn =>
          intro k hk hk' h5
          have h6 := ihn k hk (by omega) h5
          exact h.turn (k + n) (by omega) ((h4 _ (by omega) (by omega)).trans (h4 _ (by omega) (by omega)).symm) h6
      rcases hf : fwd (s + 16) with _ | _
      · refine h.run (s + 16) (by omega) fun j hj => ⟨?_, ?_⟩
        · rw [h4 _ (by omega) (by omega), h4 _ (by omega) (by omega)]
        · rw [hf]
          exact hpers j (s + 16) (by omega) (by omega) hf
      · have h5 : ∀ j < 17, fwd (s + j) = true := by
          intro j hj
          by_contra h6
          have h7 := hpers (16 - j) (s + j) (by omega) (by omega) (by simpa using h6)
          rw [show s + j + (16 - j) = s + 16 by omega, hf] at h7
          exact Bool.noConfusion h7
        refine h.run s (by omega) fun j hj => ⟨?_, ?_⟩
        · rw [h4 _ (by omega) (by omega), h4 _ (by omega) (by omega)]
        · rw [h5 j hj]
          exact (h5 0 (by norm_num)).symm
    obtain ⟨s₁, a1, b1, c1⟩ := hfind u le_rfl (by omega)
    obtain ⟨s₂, a2, b2, c2⟩ := hfind' s₁ (by omega) (by omega)
    obtain ⟨s₃, a3, b3, c3⟩ := hfind s₂ (by omega) (by omega)
    obtain ⟨s₄, a4, b4, c4⟩ := hfind' s₃ (by omega) (by omega)
    obtain ⟨s₅, a5, b5, c5⟩ := hfind s₄ (by omega) (by omega)
    have h12 : s₁ ≠ s₂ := fun e => absurd c1 (e ▸ c2.ne)
    have h23 : s₂ ≠ s₃ := fun e => absurd c3 (e ▸ c2.ne)
    have h34 : s₃ ≠ s₄ := fun e => absurd c3 (e ▸ c4.ne)
    have h45 : s₄ ≠ s₅ := fun e => absurd c5 (e ▸ c4.ne)
    -- a pin before and one after the third step
    obtain ⟨k₁, i₁, d1, e1, f1, g1⟩ := h.exists_low_pin ha P (u := s₁ + 1) (v := s₃) (by omega)
      (fun i hi => (h.shallow s₁ (by omega) i (c1 ▸ hi)).2) (fun i hi => (h.shallow s₃ (by omega) i (c3 ▸ hi)).1)
      ⟨s₂, by omega, by omega, c2⟩
    obtain ⟨k₂, i₂, d2, e2, f2, g2⟩ := h.exists_low_pin ha P (u := s₃ + 1) (v := s₅) (by omega)
      (fun i hi => (h.shallow s₃ (by omega) i (c3 ▸ hi)).2) (fun i hi => (h.shallow s₅ (by omega) i (c5 ▸ hi)).1)
      ⟨s₄, by omega, by omega, c4⟩
    exact h.no_pins_around ha hW P (k₂ - k₁) k₁ k₂ (by omega) (by omega) (fun k hk hk' => hcP k (by omega) (by omega))
      ⟨s₃, by omega, by omega, c3⟩ i₁ i₂ f1.ne f2.ne g1 g2

/-- **A walk does not join two marks.** -/
theorem IsLimitWalk.no_two_marks (h : IsLimitWalk l c fwd big x A γ φ sh) (ha : Angles m W γ φ) (hW : l ≤ W) {i j : Fin m}
    (h0 : IsLimitMark l c x A φ sh i 0) (h1 : IsLimitMark l c x A φ sh j l) : l = 0 ∧ i = j := by
  have hu := ha.unit_pos i
  have hdist : ∀ u v, u ≤ v → v ≤ l → |A u - A v| ≤ W * (2 * π / m / (W + 2)) := fun u v huv hv => by
    refine (h.abs_sub_le ha huv hv).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h1 : (v : ℝ) ≤ W := by exact_mod_cast hv.trans hW
    have h2 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
    linarith
  have hTp : 2 * π / m / (W + 2) * (W + 2) = 2 * π / m := div_mul_cancel₀ _ (by positivity)
  rcases Nat.eq_zero_or_pos l with hl | hl
  · refine ⟨hl, (pin_sep h.x_ne ha (Pin.of_exact le_rfl h0.pin) (Pin.of_exact le_rfl h1.pin) ?_).1⟩
    rw [hl, sub_self, abs_zero, add_zero, add_zero]
    exact hu
  exfalso
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (Finset.range l) c ⟨0, Finset.mem_range.2 hl⟩
  rw [Finset.mem_range] at hk₀
  set p := c k₀ with hp
  have hle : ∀ k, k < l → c k ≤ p := fun k hk => hmax k (Finset.mem_range.2 hk)
  have hγ := ha.pos p
  have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have he0 : 0 < γ p / (W + 2) := by positivity
  have hT : γ p / (W + 2) < 2 * π / m / (W + 2) := by
    refine div_lt_div_of_pos_right ?_ (by positivity)
    have := ha.top p
    nlinarith
  -- the marks do not have the largest color
  have hip : i ≠ p := by
    intro hip
    have h2 : c 0 < p := lt_of_le_of_ne (hle 0 hl) (hip ▸ h0.next hl)
    have h3 : k₀ ≠ 0 := by
      rintro rfl
      exact h2.ne rfl
    obtain ⟨k, i', h4, h5, h6, h7⟩ := h.exists_low_pin ha p (u := 0) (v := k₀) hk₀.le (fun i' hi' => h0.shallow i' (hip ▸ hi'))
      (fun i' hi' => (h.shallow k₀ hk₀ i' hi').1) ⟨0, le_rfl, by omega, h2⟩
    have h8 := hdist 0 k (Nat.zero_le _) (by omega)
    refine h6.ne ((pin_sep h.x_ne ha (Pin.of_exact le_rfl h0.pin) h7 ?_).1.symm.trans hip)
    nlinarith
  have hjp : j ≠ p := by
    intro hjp
    have h2 : c (l - 1) < p := lt_of_le_of_ne (hle _ (by omega)) (hjp ▸ h1.prev (l - 1) (by omega) (by omega))
    have h3 : k₀ ≠ l - 1 := by
      intro e
      rw [← e] at h2
      exact h2.ne rfl
    obtain ⟨k, i', h4, h5, h6, h7⟩ := h.exists_low_pin ha p (u := k₀ + 1) (v := l) le_rfl
      (fun i' hi' => (h.shallow k₀ hk₀ i' hi').2) (fun i' hi' => h1.shallow i' (hjp ▸ hi')) ⟨l - 1, by omega, by omega, h2⟩
    have h8 := hdist k l h5 le_rfl
    refine h6.ne ((pin_sep h.x_ne ha h7 (Pin.of_exact le_rfl h1.pin) ?_).1.trans hjp)
    nlinarith
  exact h.no_pins_around ha hW p l 0 l (by omega) le_rfl (fun k _ hk => hle k hk) ⟨k₀, Nat.zero_le _, hk₀, rfl⟩ i j hip hjp
    (Pin.of_exact he0.le h0.pin) (Pin.of_exact he0.le h1.pin)

/-- Suitable angles exist. -/
theorem exists_angles (m W : ℕ) : ∃ γ φ : Fin m → ℝ, Angles m W γ φ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  set q : ℝ := 2 * W + 5 with hq
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  set θ : ℝ := 2 * π / m / q ^ m with hθ
  have hθ0 : 0 < θ := by positivity
  refine ⟨fun i => θ * q ^ (i : ℕ), fun i => 2 * π / m * (i : ℕ), fun i => by positivity, fun p i hi => ?_, fun i => ?_, fun _ => rfl⟩
  · have h1 : q ^ ((i : ℕ) + 1) ≤ q ^ (p : ℕ) := pow_le_pow_right₀ hq1.le (Nat.succ_le_of_lt (Fin.lt_def.1 hi))
    have h2 : 0 < θ * q ^ (i : ℕ) := by positivity
    calc (2 * (W : ℝ) + 4) * (θ * q ^ (i : ℕ)) < q * (θ * q ^ (i : ℕ)) := mul_lt_mul_of_pos_right (by linarith) h2
      _ = θ * q ^ ((i : ℕ) + 1) := by rw [pow_succ]; ring
      _ ≤ θ * q ^ (p : ℕ) := mul_le_mul_of_nonneg_left h1 hθ0.le
  · have h1 : q ^ ((i : ℕ) + 1) ≤ q ^ m := pow_le_pow_right₀ hq1.le (Nat.succ_le_of_lt i.is_lt)
    have h2 : 0 < θ * q ^ (i : ℕ) := by positivity
    calc (2 * (W : ℝ) + 4) * (θ * q ^ (i : ℕ)) < q * (θ * q ^ (i : ℕ)) := mul_lt_mul_of_pos_right (by linarith) h2
      _ = θ * q ^ ((i : ℕ) + 1) := by rw [pow_succ]; ring
      _ ≤ θ * q ^ m := mul_le_mul_of_nonneg_left h1 hθ0.le
      _ = 2 * π / m := div_mul_cancel₀ _ (by positivity)

end Paper4
