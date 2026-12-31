import Paper4.FourData

/-!
# Paper 4: walks of forced choices in the first limit (Sections 9.2 and 9.4)

The reference rotations belong to two small angles `α` and `γ`. We keep the angles fixed and let the data approach the reference
data. A walk of forced choices becomes a walk on the sphere whose steps are exact rotations. We collect what the tests of the inverse
images tell about it in the structure `ExactWalk`.
-/

namespace Paper4

open Filter Topology
open scoped RealInnerProductSpace

local notation "𝔽" => EuclideanSpace ℝ (Fin 4)

/-- The angles of the two motions of row C in units of `γ`. -/
def unitC (c : Bool) : ℝ := cond c 2 (-3)

/-- The reference rotations for the angles `α` and `γ`. -/
noncomputable def refL {a : ℕ} (α γ : ℝ) : FourLetter a → 𝔽 ≃ₗᵢ[ℝ] 𝔽
  | (.inl _, c) => turn4 (cond c 3 1 * α)
  | (.inr false, false) => refR
  | (.inr false, true) => turn4 α
  | (.inr true, c) => turn4 (unitC c * γ)

/-- A walk of forced choices on the sphere. The predicate `sh` tells which points are shallow, that is, their depth is small
compared with `δ`. -/
structure ExactWalk (γ r : ℝ) (l : ℕ) (k : ℕ → Kind) (X : ℕ → 𝔽) (sh : ℕ → Prop) : Prop where
  norm : ∀ i < l, ‖X i‖ ^ 2 = r ^ 2 ∧ ‖X (i + 1)‖ ^ 2 = r ^ 2
  next : ∀ i, i + 1 < l → (k i).Next (k (i + 1))
  up : ∀ i < l, k i = .up → X (i + 1) = refR (X i) ∧ ⟪X (i + 1), refW⟫ ≤ 0 ∧ sh i ∧ sh (i + 1)
  down : ∀ i < l, k i = .down → X i = refR (X (i + 1)) ∧ ⟪X i, refW⟫ ≤ 0 ∧ sh i ∧ sh (i + 1)
  fwd : ∀ i < l, ∀ c, k i = .fwd c → X i = turn4 (unitC c * γ) (X (i + 1)) ∧ 0 ≤ (cond c 1 (-1) : ℝ) * ⟪X i, refE4⟫ ∧
    (sh (i + 1) → AtMark (X i))
  bwd : ∀ i < l, ∀ c, k i = .bwd c → X (i + 1) = turn4 (unitC c * γ) (X i) ∧ 0 ≤ (cond c 1 (-1) : ℝ) * ⟪X (i + 1), refE4⟫ ∧
    (sh i → AtMark (X (i + 1)))
  run_fwd : ∀ u n, u + n ≤ l → (∀ j < n, ∃ c, k (u + j) = .fwd c) →
    ∀ j < n, ∑ q ∈ Finset.range j, |⟪X (u + q), refE4⟫| ≤ |⟪X (u + j), refE4⟫|
  run_bwd : ∀ u n, u + n ≤ l → (∀ j < n, ∃ c, k (u + j) = .bwd c) →
    ∀ j < n, ∑ q ∈ Finset.range j, |⟪X (u + (n - q)), refE4⟫| ≤ |⟪X (u + (n - j)), refE4⟫|

variable {a : ℕ} {Ω : Type*} {𝓤 : Filter Ω} {D : Ω → FourData a} {α γ r : ℝ} {S : Set 𝔽}

/-- The data approach the reference data. -/
abbrev FourApproach (𝓤 : Filter Ω) (D : Ω → FourData a) (α γ : ℝ) : Prop := FourSettles 𝓤 D (refL α γ) refW refE4 refD4

theorem norm_refE4_lt : ‖refE4‖ < 2 := by
  have h1 : ‖refE4‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [refE4]
    norm_num
  nlinarith [norm_nonneg refE4]

theorem norm_refD4_lt : ‖refD4‖ < 4 := by
  have h1 : ‖refD4‖ ^ 2 = 10 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [refD4]
    norm_num
  nlinarith [norm_nonneg refD4]

section Limits

variable [𝓤.NeBot] (h : FourApproach 𝓤 D α γ) (hS : ∀ x ∈ S, ‖x‖ ≤ r) (hS' : ∀ x ∉ S, r ≤ ‖x‖) (hr : 0 ≤ r)
include h

omit [𝓤.NeBot] in
theorem FourSettles.inner_e {y : Ω → 𝔽} {Y : 𝔽} (hy : Tendsto y 𝓤 (𝓝 Y)) (c : Bool) :
    Tendsto (fun ω => (cond c 1 (-1) : ℝ) * ⟪y ω, (D ω).e⟫) 𝓤 (𝓝 (cond c 1 (-1) * ⟪Y, refE4⟫)) := (hy.inner h.e).const_mul _

theorem FourSettles.arrow_limit {c : Bool} {y z : Ω → 𝔽} {Y Z : 𝔽} (hA : ∀ᶠ ω in 𝓤, (D ω).Arrow S c (y ω) (z ω))
    (hy : Tendsto y 𝓤 (𝓝 Y)) (hz : Tendsto z 𝓤 (𝓝 Z)) : Y = turn4 (unitC c * γ) Z :=
  tendsto_nhds_unique hy ((h.letter (lC c) hz).congr' (hA.mono fun _ hω => hω.eq))

include hS hS' hr

/-- The norms at a C edge. -/
theorem FourSettles.arrow_norm {c : Bool} {y z : Ω → 𝔽} {Y Z : 𝔽} (hA : ∀ᶠ ω in 𝓤, (D ω).Arrow S c (y ω) (z ω))
    (hy : Tendsto y 𝓤 (𝓝 Y)) (hz : Tendsto z 𝓤 (𝓝 Z)) : ‖Y‖ ^ 2 = r ^ 2 ∧ ‖Z‖ ^ 2 = r ^ 2 := by
  have h1 := h.arrow_depth hS hS' hr hA
  obtain ⟨C, h2⟩ := edge_bounded h.small h1 (h.inner_e hy c) (hy.inner h.d)
  exact ⟨h.norm_limit hy (h1.and h2 |>.mono fun ω hω => ⟨hω.1.nonneg_fst, hω.2.1⟩),
    h.norm_limit hz (h1.and h2 |>.mono fun ω hω => ⟨hω.1.nonneg_snd, hω.2.2⟩)⟩

/-- The sign at a C edge. -/
theorem FourSettles.arrow_sign {c : Bool} {y z : Ω → 𝔽} {Y : 𝔽} (hA : ∀ᶠ ω in 𝓤, (D ω).Arrow S c (y ω) (z ω))
    (hy : Tendsto y 𝓤 (𝓝 Y)) : 0 ≤ (cond c 1 (-1) : ℝ) * ⟪Y, refE4⟫ :=
  edge_sign h.small (h.arrow_depth hS hS' hr hA) (h.inner_e hy c) (hy.inner h.d)

/-- A C edge whose end is shallow starts at the position of a mark. -/
theorem FourSettles.arrow_shallow {c : Bool} {y z : Ω → 𝔽} {Y : 𝔽} (hA : ∀ᶠ ω in 𝓤, (D ω).Arrow S c (y ω) (z ω))
    (hy : Tendsto y 𝓤 (𝓝 Y)) (hz : Tendsto (fun ω => depth r (D ω).t (z ω) / (D ω).δ) 𝓤 (𝓝 0)) : AtMark Y := by
  obtain ⟨h1, h2⟩ := edge_shallow h.small (h.arrow_depth hS hS' hr hA) (h.inner_e hy c) (hy.inner h.d) hz
  refine ⟨(mul_eq_zero.1 h1).resolve_left ?_, h2⟩
  cases c <;> norm_num

/-- **The limit of a mark.** -/
theorem FourSettles.mark_at {y : Ω → 𝔽} {Y : 𝔽} (hM : ∀ᶠ ω in 𝓤, (D ω).Marked S (y ω)) (hy : Tendsto y 𝓤 (𝓝 Y)) :
    AtMark Y ∧ ‖Y‖ ^ 2 = r ^ 2 := by
  have h1 := h.mark_depth hS hS' hr hM
  obtain ⟨h2, h3, C, h4⟩ := mark_limit h.small h1 (hy.inner h.e) (hy.inner h.d)
  exact ⟨⟨h2, h3⟩, h.norm_limit hy (h1.and h4 |>.mono fun ω hω => ⟨hω.1.nonneg, hω.2⟩)⟩

/-- A C edge that enters a mark starts at a zero, and its derivative is at most minus half of the one at the mark. -/
theorem FourSettles.enter {c : Bool} {y z : Ω → 𝔽} {Y Z : 𝔽} (hA : ∀ᶠ ω in 𝓤, (D ω).Arrow S c (y ω) (z ω))
    (hM : ∀ᶠ ω in 𝓤, (D ω).Marked S (z ω)) (hy : Tendsto y 𝓤 (𝓝 Y)) (hz : Tendsto z 𝓤 (𝓝 Z)) :
    ⟪Y, refE4⟫ = 0 ∧ 2 * ⟪Y, refD4⟫ + ⟪Z, refD4⟫ ≤ 0 := by
  obtain ⟨h1, h2⟩ := edge_enter h.small (h.arrow_depth hS hS' hr hA) (h.mark_depth hS hS' hr hM) (h.inner_e hy c) (hy.inner h.d)
    (hz.inner h.d)
  refine ⟨(mul_eq_zero.1 h1).resolve_left ?_, h2⟩
  cases c <;> norm_num

/-- Along a directed chain of C edges the products with `e₀` grow like powers of two. -/
theorem FourSettles.chain {n : ℕ} {β : ℕ → Bool} {y : ℕ → Ω → 𝔽} {Y : ℕ → 𝔽}
    (hA : ∀ j < n, ∀ᶠ ω in 𝓤, (D ω).Arrow S (β j) (y j ω) (y (j + 1) ω)) (hy : ∀ j < n, Tendsto (y j) 𝓤 (𝓝 (Y j))) :
    ∀ j < n, ∑ q ∈ Finset.range j, |⟪Y q, refE4⟫| ≤ |⟪Y j, refE4⟫| := by
  have hs := h.small
  set A : ℕ → Ω → ℝ := fun j ω => (cond (β j) 1 (-1) : ℝ) * ⟪y j ω, (D ω).e⟫ with hAdef
  have hd := fun j hj => h.arrow_depth hS hS' hr (hA j hj)
  have ha : ∀ j < n, Tendsto (A j) 𝓤 (𝓝 (cond (β j) 1 (-1) * ⟪Y j, refE4⟫)) := fun j hj => h.inner_e (hy j hj) (β j)
  have hb : ∀ j < n, Tendsto (fun ω => ⟪y j ω, (D ω).d⟫) 𝓤 (𝓝 ⟪Y j, refD4⟫) := fun j hj => (hy j hj).inner h.d
  have habs : ∀ j < n, (cond (β j) 1 (-1) : ℝ) * ⟪Y j, refE4⟫ = |⟪Y j, refE4⟫| := by
    intro j hj
    have h1 := h.arrow_sign hS hS' hr (hA j hj) (hy j hj)
    rw [← abs_of_nonneg h1, abs_mul]
    cases β j <;> simp
  have key : ∀ j < n, ∃ err : Ω → ℝ, Tendsto err 𝓤 (𝓝 0) ∧
      ∀ᶠ ω in 𝓤, ∑ q ∈ Finset.range j, A q ω - err ω ≤ depth r (D ω).t (y j ω) := by
    intro j
    induction j with
    | zero =>
      intro hj
      refine ⟨fun _ => 0, tendsto_const_nhds, (hd 0 hj).mono fun ω hω => ?_⟩
      rw [Finset.sum_range_zero, sub_zero]
      exact hω.nonneg_fst
    | succ j ih =>
      intro hj
      obtain ⟨err, h1, h2⟩ := ih (by omega)
      have h3 : Tendsto (fun ω => err ω - (D ω).δ * ⟪y j ω, (D ω).d⟫ + 18 * (D ω).t) 𝓤 (𝓝 (0 - 0 * ⟪Y j, refD4⟫ + 18 * 0)) :=
        (h1.sub (hs.tendsto.mul (hb j (by omega)))).add (hs.tendsto_scale.const_mul 18)
      rw [zero_mul, mul_zero, sub_zero, add_zero] at h3
      refine ⟨_, h3, ?_⟩
      filter_upwards [h2, hd j (by omega)] with ω h4 h5
      rw [Finset.sum_range_succ]
      have h6 := h5.lower
      change _ + A j ω + _ - _ ≤ _ at h6
      linarith
  intro j hj
  obtain ⟨err, h1, h2⟩ := key j hj
  rw [← habs j hj]
  have h3 : Tendsto (fun ω => ∑ q ∈ Finset.range j, A q ω - err ω + (D ω).δ * ⟪y j ω, (D ω).d⟫ - 18 * (D ω).t) 𝓤
      (𝓝 (∑ q ∈ Finset.range j, |⟪Y q, refE4⟫| - 0 + 0 * ⟪Y j, refD4⟫ - 18 * 0)) := by
    refine (((tendsto_finsetSum _ fun q hq => ?_).sub h1).add (hs.tendsto.mul (hb j hj))).sub (hs.tendsto_scale.const_mul 18)
    have hi : q < n := (Finset.mem_range.1 hq).trans hj
    rw [← habs q hi]
    exact ha q hi
  rw [zero_mul, mul_zero, sub_zero, sub_zero, add_zero] at h3
  refine le_of_tendsto_of_tendsto h3 (ha j hj) ?_
  filter_upwards [h2, hd j hj] with ω h4 h5
  have h6 := h5.other
  change _ - A j ω + _ ≤ _ at h6
  linarith

variable {l : ℕ} {x : Ω → ℕ → 𝔽} {k : ℕ → Kind} {X : ℕ → 𝔽}

/-- **The first limit of a walk of forced choices.** -/
theorem FourSettles.exactWalk (hW : ∀ᶠ ω in 𝓤, (D ω).Walk S l (x ω) k)
    (hX : ∀ i ≤ l, Tendsto (fun ω => x ω i) 𝓤 (𝓝 (X i))) :
    ExactWalk γ r l k X fun i => Tendsto (fun ω => depth r (D ω).t (x ω i) / (D ω).δ) 𝓤 (𝓝 0) := by
  have hF : ∀ i < l, ∀ c, k i = .fwd c → ∀ᶠ ω in 𝓤, (D ω).Arrow S c (x ω i) (x ω (i + 1)) := fun i hi c hc =>
    hW.mono fun ω hω => by
      have h1 := hω.step i hi
      rw [hc] at h1
      exact h1
  have hB : ∀ i < l, ∀ c, k i = .bwd c → ∀ᶠ ω in 𝓤, (D ω).Arrow S c (x ω (i + 1)) (x ω i) := fun i hi c hc =>
    hW.mono fun ω hω => by
      have h1 := hω.step i hi
      rw [hc] at h1
      exact h1
  have hU : ∀ i < l, k i = .up → ∀ᶠ ω in 𝓤, (D ω).L lR (x ω i) = x ω (i + 1) ∧ (D ω).Bare S (x ω (i + 1)) := fun i hi hc =>
    hW.mono fun ω hω => by
      have h1 := hω.step i hi
      rw [hc] at h1
      exact h1
  have hDn : ∀ i < l, k i = .down → ∀ᶠ ω in 𝓤, (D ω).L lR (x ω (i + 1)) = x ω i ∧ (D ω).Bare S (x ω i) := fun i hi hc =>
    hW.mono fun ω hω => by
      have h1 := hω.step i hi
      rw [hc] at h1
      exact h1
  have hrot : ∀ i j, i ≤ l → j ≤ l → (∀ᶠ ω in 𝓤, (D ω).L lR (x ω i) = x ω j) → X j = refR (X i) := by
    intro i j hi hj h1
    have h2 := h.letter lR (hX i hi)
    refine tendsto_nhds_unique (hX j hj) (h2.congr' (h1.mono fun ω hω => ?_))
    rw [FourData.move_apply, hω]
    exact add_zero _
  have hdep : ∀ i j, (∀ᶠ ω in 𝓤, (D ω).L lR (x ω i) = x ω j) → ∀ᶠ ω in 𝓤, depth r (D ω).t (x ω j) / (D ω).δ =
      depth r (D ω).t (x ω i) / (D ω).δ := fun i j h1 => h1.mono fun ω hω => by
    rw [← hω, depth, depth, LinearIsometryEquiv.norm_map]
  have hn : ∀ i j, X j = refR (X i) → ‖X j‖ ^ 2 = r ^ 2 → ‖X i‖ ^ 2 = r ^ 2 := fun i j h1 h2 => by
    rwa [h1, LinearIsometryEquiv.norm_map] at h2
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi hc => ?_, fun i hi hc => ?_, fun i hi c hc => ?_, fun i hi c hc => ?_,
    fun u n hu hc => ?_, fun u n hu hc => ?_⟩
  · -- the norms
    rcases hc : k i with _ | _ | c | c
    · have h1 := hU i hi hc
      obtain ⟨-, h2, -⟩ := h.bare_limit hS hS' hr (h1.mono fun _ hω => hω.2) (hX (i + 1) hi)
      exact ⟨hn i (i + 1) (hrot i (i + 1) hi.le hi (h1.mono fun _ hω => hω.1)) h2, h2⟩
    · have h1 := hDn i hi hc
      obtain ⟨-, h2, -⟩ := h.bare_limit hS hS' hr (h1.mono fun _ hω => hω.2) (hX i hi.le)
      exact ⟨h2, hn (i + 1) i (hrot (i + 1) i hi hi.le (h1.mono fun _ hω => hω.1)) h2⟩
    · exact h.arrow_norm hS hS' hr (hF i hi c hc) (hX i hi.le) (hX (i + 1) hi)
    · exact (h.arrow_norm hS hS' hr (hB i hi c hc) (hX (i + 1) hi) (hX i hi.le)).symm
  · obtain ⟨ω₀, hω₀⟩ := hW.exists
    exact hω₀.next i hi
  · have h1 := hU i hi hc
    obtain ⟨h2, -, h3⟩ := h.bare_limit hS hS' hr (h1.mono fun _ hω => hω.2) (hX (i + 1) hi)
    exact ⟨hrot i (i + 1) hi.le hi (h1.mono fun _ hω => hω.1), h2, h3.congr' (hdep i (i + 1) (h1.mono fun _ hω => hω.1)), h3⟩
  · have h1 := hDn i hi hc
    obtain ⟨h2, -, h3⟩ := h.bare_limit hS hS' hr (h1.mono fun _ hω => hω.2) (hX i hi.le)
    exact ⟨hrot (i + 1) i hi hi.le (h1.mono fun _ hω => hω.1), h2, h3, h3.congr' (hdep (i + 1) i (h1.mono fun _ hω => hω.1))⟩
  · have h1 := hF i hi c hc
    exact ⟨h.arrow_limit h1 (hX i hi.le) (hX (i + 1) hi), h.arrow_sign hS hS' hr h1 (hX i hi.le),
      fun h2 => h.arrow_shallow hS hS' hr h1 (hX i hi.le) h2⟩
  · have h1 := hB i hi c hc
    exact ⟨h.arrow_limit h1 (hX (i + 1) hi) (hX i hi.le), h.arrow_sign hS hS' hr h1 (hX (i + 1) hi),
      fun h2 => h.arrow_shallow hS hS' hr h1 (hX (i + 1) hi) h2⟩
  · choose! c hc using hc
    exact h.chain hS hS' hr (β := c) (y := fun j ω => x ω (u + j)) (Y := fun j => X (u + j))
      (fun j hj => hF (u + j) (by omega) (c j) (hc j hj)) fun j hj => hX _ (by omega)
  · choose! c hc using hc
    refine h.chain hS hS' hr (β := fun j => c (n - 1 - j)) (y := fun j ω => x ω (u + (n - j))) (Y := fun j => X (u + (n - j)))
      (fun j hj => ?_) fun j hj => hX _ (by omega)
    have h1 := hB (u + (n - 1 - j)) (by omega) _ (hc (n - 1 - j) (by omega))
    rwa [show u + (n - 1 - j) + 1 = u + (n - j) by omega, show u + (n - 1 - j) = u + (n - (j + 1)) by omega] at h1

end Limits

end Paper4
