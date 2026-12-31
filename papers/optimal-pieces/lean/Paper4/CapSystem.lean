import Paper4.LostSources

/-!
# Paper 4: why all finite sets expand (Section 6)

This file contains the count of Section 6 without any geometry. `U` is the ball, `R` the cap set, `C` the small ball
at the center, and `t` is the motion that takes a source ball `t⁻¹ C` to the center. The remaining sources are the
points of `U` outside `R`, `C` and `t⁻¹ C`. Row zero has the motions `1`, `b` and `t` and the targets `U \ (R ∪ C)`.
Every other row has three rotations and the targets `U \ C`. The structure `CapSystem` lists what the geometry has to
supply. The result is `CapSystem.card_targets`: every finite set of targets has more neighbors, by a fixed factor.
-/

namespace Paper4

open MulAction FreeGroup

variable {J X : Type*} [MulAction (Rot J) X]

/-- The hypotheses for the count. The function `κ` is a rough form of the norm: it is invariant under rotations and
separates the cap set from the small balls `C`, `t⁻¹ C`, `t⁻¹ t⁻¹ C` and `t⁻¹ b t⁻¹ C`. The set `G` consists of
the points from which `t⁻¹` does not leave the ball. -/
structure CapSystem (t : Equiv.Perm X) (U R C G : Set X) (κ : X → ℕ) (c : X) (L : ℕ) : Prop where
  L_pos : 1 ≤ L
  inv_U : ∀ (g : Rot J), ∀ x ∈ U, g • x ∈ U
  inv_C : ∀ (g : Rot J), ∀ x ∈ C, g • x ∈ C
  inv_R : ∀ x, rotB J • x ∈ R ↔ x ∈ R
  cyc : ∀ x ∈ U, x ∉ C → IsCyclic (stabilizer (Rot J) x)
  inv_κ : ∀ (g : Rot J) x, κ (g • x) = κ x
  κ_C : ∀ x ∈ C, κ x = 0
  κ_R : ∀ x ∈ R, κ x = 1
  κ_0 : ∀ x, t x ∈ C → κ x = 2
  κ_1 : ∀ x, t (t x) ∈ C → κ x = 3
  κ_2 : ∀ x, t ((rotB J)⁻¹ • t x) ∈ C → κ x = 4
  apart_R : ∀ g ∈ words J (200 * L + 6), ∀ x ∈ R, g • x ∈ R → g ∈ Subgroup.zpowers (rotB J)
  apart_0 : ∀ g ∈ words J (200 * L + 6), ∀ x, t x ∈ C → t (g • x) ∈ C → g = 1
  apart_1 : ∀ g ∈ words J (200 * L + 6), ∀ x, t (t x) ∈ C → t (t (g • x)) ∈ C → g = 1
  apart_2 : ∀ g ∈ words J (200 * L + 6), ∀ x, t ((rotB J)⁻¹ • t x) ∈ C → t ((rotB J)⁻¹ • t (g • x)) ∈ C → g = 1
  inf : ∀ (x : X) (i : ℤ), i ≠ 0 → rotB J ^ i • x = x → rotB J • x = x
  move_fix : ∀ x, x ∈ R ∨ x ∈ C → rotB J • t x ≠ t x
  move : ∀ x y, x ∈ R ∨ x ∈ C → y ∈ R ∨ y ∈ C → ∀ l : ℕ, 0 < l → l < 100 * L → rotB J ^ l • t x ≠ t y
  good : ∀ y : X, ∃ i < L, rotB J ^ i • y ∈ G
  up : ∀ y ∈ U, y ∉ R → y ∈ G ∨ rotB J • y = y → t.symm y ∈ U
  sub_1 : ∀ x, t (t x) ∈ C → x ∈ U
  sub_2 : ∀ x, t ((rotB J)⁻¹ • t x) ∈ C → x ∈ U
  c_fix : rotB J • c = c
  tc_fix : rotB J • t c = t c
  tc_ne : t c ≠ c
  axis : ∀ y, rotB J • y = y → y ≠ t c → rotB J • t.symm y ≠ t.symm y
  axis' : ∀ y y', rotB J • y = y → rotB J • y' = y' → y ≠ t c → ∀ i : ℤ, rotB J ^ i • t.symm y = t.symm y' → y = y'
  two : ∀ Y₁ Y₂ Y₃ : Finset X, c ∉ Y₁ → c ∉ Y₂ → (∀ x ∈ Y₂, x ∉ Y₃ → t.symm (rotB J • t x) ∈ Y₂) →
    ∀ T : Finset X, T ⊆ Y₁ → T ⊆ Y₂ → T.card ≤ (runEnds (rotB J) Y₁).card + Y₃.card

namespace CapSystem

variable {t : Equiv.Perm X} {U R C G : Set X} {κ : X → ℕ} {c : X} {L : ℕ}

/-- The sources of the graph. -/
def sources (t : Equiv.Perm X) (U R C : Set X) : Set X := {x | x ∈ U ∧ x ∉ R ∧ x ∉ C ∧ t x ∉ C}

/-- The lost sources of the rows of three rotations. -/
def lost (t : Equiv.Perm X) (R C : Set X) : Set X := {x | x ∈ R ∨ t x ∈ C}

variable (J) in
/-- The sources of the special targets of row zero. -/
def nearZero (t : Equiv.Perm X) (C : Set X) : Set X :=
  {x | t (rotB J • x) ∈ C ∨ t ((rotB J)⁻¹ • x) ∈ C ∨ t (t x) ∈ C ∨ t ((rotB J)⁻¹ • t x) ∈ C}

variable (J) in
/-- The sources of the special targets of the other rows. -/
def nearLost (t : Equiv.Perm X) (R C : Set X) : Set X :=
  {x | ∃ q : J × X, ∃ i k, k ≠ i ∧ srcOf q i ∈ lost t R C ∧ x = srcOf q k}

section Words

variable (h : CapSystem (J := J) t U R C G κ c L)

include h

theorem inv_C' (g : Rot J) (x : X) : g • x ∈ C ↔ x ∈ C := by
  refine ⟨fun h1 => ?_, h.inv_C g x⟩
  have h2 := h.inv_C g⁻¹ _ h1
  rwa [inv_smul_smul] at h2

theorem inv_U' (g : Rot J) (x : X) : g • x ∈ U ↔ x ∈ U := by
  refine ⟨fun h1 => ?_, h.inv_U g x⟩
  have h2 := h.inv_U g⁻¹ _ h1
  rwa [inv_smul_smul] at h2

theorem inv_R' (x : X) : (rotB J)⁻¹ • x ∈ R ↔ x ∈ R := by
  rw [← h.inv_R, smul_inv_smul]

theorem apart_lost {N : ℕ} (hN : N ≤ 200 * L + 6) : Apart J N (lost t R C) := by
  intro g hg x hx hgx
  have hg' := words_mono hN hg
  rcases hx with hx | hx
  · rcases hgx with h1 | h1
    · exact h.apart_R g hg' x hx h1
    · have h2 := h.κ_0 _ h1
      rw [h.inv_κ, h.κ_R x hx] at h2
      omega
  · rcases hgx with h1 | h1
    · have h2 := h.κ_R _ h1
      rw [h.inv_κ, h.κ_0 x hx] at h2
      omega
    · rw [h.apart_0 g hg' x hx h1]
      exact Subgroup.one_mem _

/-- A source of a special target of one of the other rows is a short word away from a lost source. -/
theorem nearLost_form {x : X} (hx : x ∈ nearLost J t R C) :
    ∃ (j : J) (i k : Fin 3) (y : X), k ≠ i ∧ y ∈ lost t R C ∧ x = ((rot j k)⁻¹ * rot j i) • y := by
  obtain ⟨q, i, k, hki, hi, rfl⟩ := hx
  exact ⟨q.1, i, k, _, hki, hi, srcOf_eq q i k⟩

/-- Special targets of row zero have sources that differ by powers of `b` from one of three small balls. -/
theorem nearZero_form {x : X} (hx : x ∈ nearZero J t C) :
    (∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∃ y, t y ∈ C ∧ x = rotB J ^ e • y) ∨ t (t x) ∈ C ∨ t ((rotB J)⁻¹ • t x) ∈ C := by
  rcases hx with h1 | h1 | h1 | h1
  · exact Or.inl ⟨-1, Or.inr rfl, _, h1, by rw [zpow_neg_one, inv_smul_smul]⟩
  · exact Or.inl ⟨1, Or.inl rfl, _, h1, by rw [zpow_one, smul_inv_smul]⟩
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)

theorem κ_lost {y : X} (hy : y ∈ lost t R C) : κ y = 1 ∨ κ y = 2 := by
  rcases hy with h1 | h1
  · exact Or.inl (h.κ_R y h1)
  · exact Or.inr (h.κ_0 y h1)

theorem lost_of_κ {y : X} (hy : y ∈ lost t R C) (h2 : κ y = 2) : t y ∈ C := by
  rcases hy with h1 | h1
  · have := h.κ_R y h1
    omega
  · exact h1

/-- A power of `b` takes a source of a special target of one of the other rows to no source of a special target of
row zero. -/
theorem not_mixed {x : X} {l : ℤ} (hl : l.natAbs ≤ 100 * L) (hx : x ∈ nearLost J t R C)
    (hx' : rotB J ^ l • x ∈ nearZero J t C) : False := by
  obtain ⟨j, i, k, y, hki, hy, rfl⟩ := h.nearLost_form hx
  have h0 := h.κ_lost hy
  rcases h.nearZero_form hx' with ⟨e, he, y', hy', e'⟩ | h1 | h1
  · have h2 : y' = (rotB J ^ (l - e) * ((rot j k)⁻¹ * rot j i)) • y := by
      rw [mul_smul, sub_eq_neg_add, zpow_add, mul_smul, e', zpow_neg, inv_smul_smul]
    have h3 := h.κ_0 y' hy'
    rw [h2, h.inv_κ] at h3
    have h4 := h.lost_of_κ hy h3
    have h5 : l - e = l - e := rfl
    have h6 : rotB J ^ (l - e) * ((rot j k)⁻¹ * rot j i) ∈ words J (200 * L + 6) := by
      refine words_mono (N := (100 * L + 1) + 2) (by omega) (mul_mem_words (zpow_mem_words ?_) (quot_mem_words _ _ _))
      rcases he with rfl | rfl <;> omega
    have h7 := h.apart_0 _ h6 y h4 (by rw [← h2]; exact hy')
    have h8 : (rot j k)⁻¹ * rot j i ∈ Subgroup.zpowers (rotB J) := by
      rw [eq_inv_of_mul_eq_one_right h7]
      exact Subgroup.inv_mem _ (Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _)
    exact hki (eq_of_rot_mem h8)
  · have h2 := h.κ_1 _ h1
    rw [h.inv_κ, h.inv_κ] at h2
    omega
  · have h2 := h.κ_2 _ h1
    rw [h.inv_κ, h.inv_κ] at h2
    omega

/-- **The special targets are far apart (statement (25)).** -/
theorem sparse {Y : Finset X} (hY : ∀ x ∈ Y, x ∈ sources t U R C) :
    Sparse (rotB J) (100 * L) (nearZero J t C ∪ nearLost J t R C) Y := by
  intro x hx l hl hlM hx'
  have hz : ∀ y : X, rotB J ^ l • y = rotB J ^ (l : ℤ) • y := fun y => by rw [zpow_natCast]
  rw [hz] at hx'
  rcases hx with hx | hx
  · rcases hx' with hx' | hx'
    · -- both belong to row zero
      rcases h.nearZero_form hx with ⟨e, he, y, hy, rfl⟩ | h1 | h1
      · rcases h.nearZero_form hx' with ⟨e', he', y', hy', e1⟩ | h1 | h1
        · have h2 : y' = rotB J ^ (l + e - e') • y := by
            rw [← mul_smul, ← zpow_add] at e1
            rw [show (l : ℤ) + e - e' = -e' + (l + e) by ring, zpow_add, mul_smul, e1, zpow_neg, inv_smul_smul]
          have h3 : rotB J ^ (l + e - e') ∈ words J (200 * L + 6) := zpow_mem_words (by
            rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> omega)
          have h4 := rotB_zpow_eq_one (h.apart_0 _ h3 y hy (by rw [← h2]; exact hy'))
          have h5 : e = -1 := by rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> omega
          refine ⟨1, one_pos, by rcases he' with rfl | rfl <;> omega, fun h6 => ?_⟩
          have h7 := (hY _ h6).2.2.2
          rw [h5, zpow_neg_one, pow_one, smul_inv_smul] at h7
          exact h7 hy
        · have h2 := h.κ_1 _ h1
          rw [h.inv_κ, h.inv_κ, h.κ_0 y hy] at h2
          omega
        · have h2 := h.κ_2 _ h1
          rw [h.inv_κ, h.inv_κ, h.κ_0 y hy] at h2
          omega
      · have h0 := h.κ_1 _ h1
        rcases h.nearZero_form hx' with ⟨e', he', y', hy', e1⟩ | h2 | h2
        · have h3 := congrArg κ e1
          rw [h.inv_κ, h.inv_κ, h.κ_0 y' hy', h0] at h3
          omega
        · have h3 := rotB_zpow_eq_one (h.apart_1 _ (zpow_mem_words (by omega)) x h1 h2)
          omega
        · have h3 := h.κ_2 _ h2
          rw [h.inv_κ, h0] at h3
          omega
      · have h0 := h.κ_2 _ h1
        rcases h.nearZero_form hx' with ⟨e', he', y', hy', e1⟩ | h2 | h2
        · have h3 := congrArg κ e1
          rw [h.inv_κ, h.inv_κ, h.κ_0 y' hy', h0] at h3
          omega
        · have h3 := h.κ_1 _ h2
          rw [h.inv_κ, h0] at h3
          omega
        · have h3 := rotB_zpow_eq_one (h.apart_2 _ (zpow_mem_words (by omega)) x h1 h2)
          omega
    · refine (h.not_mixed (l := -l) (by omega) hx' ?_).elim
      rw [zpow_neg, inv_smul_smul]
      exact hx
  · rcases hx' with hx' | hx'
    · exact (h.not_mixed (by omega) hx hx').elim
    · -- both belong to the other rows
      exfalso
      obtain ⟨j, i, k, y, hki, hy, rfl⟩ := h.nearLost_form hx
      obtain ⟨j', i', k', y', hki', hy', e1⟩ := h.nearLost_form hx'
      have h2 : y' = (((rot j' k')⁻¹ * rot j' i')⁻¹ * rotB J ^ (l : ℤ) * ((rot j k)⁻¹ * rot j i)) • y := by
        rw [mul_smul, mul_smul, e1, inv_smul_smul]
      have h3 := h.apart_lost le_rfl _ (words_mono (N := 2 + 100 * L + 2) (by omega)
        (mul_mem_words (mul_mem_words (quot_inv_mem_words j' k' i') (zpow_mem_words (n := l) (by omega)))
          (quot_mem_words j k i))) y hy (by rw [← h2]; exact hy')
      exact quot_zpow_quot_notMem (by omega) hki hki' h3

/-- The points near the special targets of row zero are powers of `b` away from three small balls. -/
theorem near_form {Y : Finset X} {x : X} (hx : Near (rotB J) (100 * L) (nearZero J t C) Y x) :
    ∃ n : ℤ, n.natAbs ≤ 100 * L ∧ ∃ y, x = rotB J ^ n • y ∧
      (t y ∈ C ∨ t (t y) ∈ C ∨ t ((rotB J)⁻¹ • t y) ∈ C) := by
  obtain ⟨a, ha, l, hl, hx⟩ := hx
  have h1 : ∃ n : ℤ, n.natAbs ≤ l ∧ x = rotB J ^ n • a := by
    rcases hx with ⟨_, hx⟩ | ⟨_, hx⟩
    · exact ⟨l, by omega, by rw [hx, zpow_natCast]⟩
    · exact ⟨-l, by omega, by rw [hx, zpow_neg, zpow_natCast, inv_pow]⟩
  obtain ⟨n, hn, rfl⟩ := h1
  rcases h.nearZero_form ha with ⟨e, he, y, hy, rfl⟩ | h1 | h1
  · refine ⟨n + e, by rcases he with rfl | rfl <;> omega, y, by rw [zpow_add, mul_smul], Or.inl hy⟩
  · exact ⟨n, by omega, a, rfl, Or.inr (Or.inl h1)⟩
  · exact ⟨n, by omega, a, rfl, Or.inr (Or.inr h1)⟩

/-- **At most one edge of a target leads to these points (statement (26)).** -/
theorem near_unique {Y : Finset X} {q : J × X} {i k : Fin 3}
    (hi : Near (rotB J) (100 * L) (nearZero J t C) Y (srcOf q i))
    (hk : Near (rotB J) (100 * L) (nearZero J t C) Y (srcOf q k)) : i = k := by
  obtain ⟨n, hn, y, e, hy⟩ := h.near_form hi
  obtain ⟨n', hn', y', e', hy'⟩ := h.near_form hk
  set w : Rot J := rotB J ^ (-n') * ((rot q.1 k)⁻¹ * rot q.1 i) * rotB J ^ n with hw
  have h1 : y' = w • y := by
    rw [hw, mul_smul, mul_smul, ← e, ← srcOf_eq, e', zpow_neg, inv_smul_smul]
  have h2 : w ∈ words J (200 * L + 6) := words_mono (N := 100 * L + 2 + 100 * L) (by omega)
    (mul_mem_words (mul_mem_words (zpow_mem_words (by omega)) (quot_mem_words _ _ _)) (zpow_mem_words hn))
  have h3 : κ y' = κ y := by rw [h1, h.inv_κ]
  have h4 : w = 1 := by
    rcases hy with hy | hy | hy <;> rcases hy' with hy' | hy' | hy'
    · exact h.apart_0 w h2 y hy (by rw [← h1]; exact hy')
    · rw [h.κ_0 _ hy, h.κ_1 _ hy'] at h3; omega
    · rw [h.κ_0 _ hy, h.κ_2 _ hy'] at h3; omega
    · rw [h.κ_1 _ hy, h.κ_0 _ hy'] at h3; omega
    · exact h.apart_1 w h2 y hy (by rw [← h1]; exact hy')
    · rw [h.κ_1 _ hy, h.κ_2 _ hy'] at h3; omega
    · rw [h.κ_2 _ hy, h.κ_0 _ hy'] at h3; omega
    · rw [h.κ_2 _ hy, h.κ_1 _ hy'] at h3; omega
    · exact h.apart_2 w h2 y hy (by rw [← h1]; exact hy')
  have h5 : (rot q.1 k)⁻¹ * rot q.1 i ∈ Subgroup.zpowers (rotB J) := by
    have h6 : (rot q.1 k)⁻¹ * rot q.1 i = rotB J ^ n' * rotB J ^ (-n) := by
      have h7 : (rot q.1 k)⁻¹ * rot q.1 i = rotB J ^ n' * w * rotB J ^ (-n) := by
        rw [hw]
        group
      rw [h7, h4, mul_one]
    rw [h6, ← zpow_add]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _
  exact (eq_of_rot_mem h5).symm

end Words

end CapSystem

end Paper4
