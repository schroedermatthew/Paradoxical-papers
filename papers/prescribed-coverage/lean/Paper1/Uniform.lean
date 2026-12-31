import Paper1.Local

/-!
# Paper 1: the margin in Section 4.5

`textMargin e D b` is the margin `δ = min {e/2, γ/(2c)}` at the end of Section 4.5. For signed lists with
at most `Δ` members it is at least `(e²/(12Δ(Δ+1)))²`.
-/

namespace Paper1

/-- A graph with at least one vertex has no margin greater than one. -/
theorem TutteMargin.le_one {V : Type*} {G : SimpleGraph V} {W : Set V} {e : ℝ}
    (hT : TutteMargin G W e) {x : V} (hx : x ∈ W) : e ≤ 1 := by
  have h := hT {x} ∅ (fun y hy => by rwa [Finset.mem_singleton.1 hy])
    fun c hc => absurd hc (Finset.notMem_empty c)
  simpa using h

/-- The margin `δ = min {e/2, γ/(2c)}` at the end of Section 4.5, with the numbers of Section 4.4:
`c = 2D/e`, `λ = ⌈2cb⌉` and `γ = 1/(2b(λ+1))`. Here `D` bounds the signed lists on `B₁`, and `b` is the
size of `B₁` or a larger number. -/
noncomputable def textMargin (e : ℝ) (D : ℕ) (b : ℝ) : ℝ :=
  let c : ℝ := 2 * D / e
  let l : ℕ := ⌈2 * c * b⌉₊
  let γ : ℝ := 1 / (2 * b * ((l : ℝ) + 1))
  min (e / 2) (γ / (2 * c))

theorem textMargin_pos {e : ℝ} (he : 0 < e) {D : ℕ} (hD : 0 < D) {b : ℝ} (hb : 0 < b) :
    0 < textMargin e D b := by
  have h1 : (0 : ℝ) < D := by exact_mod_cast hD
  unfold textMargin
  exact lt_min (by positivity) (by positivity)

theorem textMargin_le {e : ℝ} (he : 0 < e) (D : ℕ) (b : ℝ) : textMargin e D b ≤ e :=
  (min_le_left _ _).trans (by linarith)

/-- Larger numbers in place of `D` and of `|B₁|` can only decrease the margin (end of Section 4.5). -/
theorem textMargin_anti {e : ℝ} (he : 0 < e) {D D' : ℕ} {b b' : ℝ} (hD : 0 < D) (hDD : D ≤ D')
    (hb : 0 < b) (hbb : b ≤ b') : textMargin e D' b' ≤ textMargin e D b := by
  have h1 : (0 : ℝ) < D := by exact_mod_cast hD
  have h2 : (D : ℝ) ≤ D' := by exact_mod_cast hDD
  have hc : 2 * (D : ℝ) / e ≤ 2 * D' / e := div_le_div_of_nonneg_right (by linarith) he.le
  have hl' : ⌈2 * (2 * (D : ℝ) / e) * b⌉₊ ≤ ⌈2 * (2 * (D' : ℝ) / e) * b'⌉₊ :=
    Nat.ceil_mono (mul_le_mul (by linarith) hbb hb.le (by positivity))
  have hl : ((⌈2 * (2 * (D : ℝ) / e) * b⌉₊ : ℕ) : ℝ) ≤ (⌈2 * (2 * (D' : ℝ) / e) * b'⌉₊ : ℕ) :=
    Nat.cast_le.2 hl'
  have h5 : (0 : ℝ) < 2 * D / e := by positivity
  unfold textMargin
  refine min_le_min le_rfl ?_
  refine div_le_div₀ (by positivity) ?_ (by positivity) (by linarith)
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)

/-- **The closed form for bounded lists** (end of Section 4.5). With `Δ` for `D` and `2(Δ+1)/e` for the
size of `B₁` the margin is at least `(e²/(12Δ(Δ+1)))²`. -/
theorem closed_le_textMargin {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) {Δ : ℕ} (hΔ : 0 < Δ) :
    (e ^ 2 / (12 * Δ * (Δ + 1))) ^ 2 ≤ textMargin e Δ (2 * (Δ + 1) / e) := by
  have h1 : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Δ * (Δ + 1) := ⟨_, rfl⟩
  have hK2 : 2 ≤ K := by
    rw [hK]
    nlinarith
  have hK0 : 0 < K := by linarith
  have he2 : e ^ 2 ≤ e := by
    calc e ^ 2 ≤ e ^ 1 := pow_le_pow_of_le_one he.le he1 (by norm_num)
      _ = e := pow_one e
  have hc : 12 * (Δ : ℝ) * (Δ + 1) = 12 * K := by
    rw [hK]
    ring
  -- `λ + 1 ≤ 9K/e²`
  have hl : ((⌈2 * (2 * (Δ : ℝ) / e) * (2 * (Δ + 1) / e)⌉₊ : ℕ) : ℝ) + 1 ≤ 9 * K / e ^ 2 := by
    have h2 : 2 * (2 * (Δ : ℝ) / e) * (2 * (Δ + 1) / e) = 8 * K / e ^ 2 := by
      rw [hK]
      field_simp
      ring
    have h3 := (Nat.ceil_lt_add_one (show 0 ≤ 8 * K / e ^ 2 by positivity)).le
    have h4 : 2 ≤ K / e ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have h5 : 9 * K / e ^ 2 = 8 * K / e ^ 2 + K / e ^ 2 := by ring
    rw [h2]
    linarith
  unfold textMargin
  rw [hc]
  refine le_min ?_ ?_
  · have h2 : e ^ 2 / (12 * K) ≤ e / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h3 : 0 ≤ e ^ 2 / (12 * K) := by positivity
    have h4 : e ^ 2 / (12 * K) ≤ 1 := by linarith
    calc (e ^ 2 / (12 * K)) ^ 2 ≤ (e ^ 2 / (12 * K)) ^ 1 :=
          pow_le_pow_of_le_one h3 h4 (by norm_num)
      _ ≤ e / 2 := by rwa [pow_one]
  · have hl0 : (0 : ℝ) ≤ ((⌈2 * (2 * (Δ : ℝ) / e) * (2 * (Δ + 1) / e)⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
    generalize ((⌈2 * (2 * (Δ : ℝ) / e) * (2 * (Δ + 1) / e)⌉₊ : ℕ) : ℝ) = l at hl hl0 ⊢
    have h2 : 1 / (2 * (2 * ((Δ : ℝ) + 1) / e) * (l + 1)) / (2 * (2 * Δ / e)) =
        e ^ 2 / (16 * K * (l + 1)) := by
      rw [hK]
      field_simp
      ring
    rw [h2, le_div_iff₀ (by positivity)]
    calc (e ^ 2 / (12 * K)) ^ 2 * (16 * K * (l + 1))
        ≤ (e ^ 2 / (12 * K)) ^ 2 * (16 * K * (9 * K / e ^ 2)) := by gcongr
      _ = e ^ 2 := by
          field_simp
          ring

end Paper1
