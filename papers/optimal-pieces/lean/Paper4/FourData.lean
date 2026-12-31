import Paper4.Cubic
import Paper4.Depth
import Paper4.MarkLimit

/-!
# Paper 4: the rows in dimension four (Sections 9.1 and 9.2)

There are `a` rows of type A, one row of type B and one row of type C. Each row has the identity and two more motions. In row A both
are rotations about the center. In row B they are a rotation `R` about the center and `x ↦ S x + t b w`. In row C they are
`x ↦ U x + t (e + δ d)` and `x ↦ V x + t (- e + δ d)`. We let `δ`, `b / δ` and `t` tend to zero and study what is left of the
choices near the sphere.
-/

namespace Paper4

open Filter Topology
open scoped RealInnerProductSpace

local notation "𝔽" => EuclideanSpace ℝ (Fin 4)

/-- The rows: `inl j` has type A, `inr false` has type B and `inr true` has type C. -/
abbrev FourRow (a : ℕ) := Fin a ⊕ Bool

/-- The motions of the rows besides the identity. -/
abbrev FourLetter (a : ℕ) := FourRow a × Bool

/-- The rotation `R` and the other motion of row B, and the motions of row C. -/
abbrev lR {a : ℕ} : FourLetter a := (.inr false, false)

abbrev lS {a : ℕ} : FourLetter a := (.inr false, true)

abbrev lC {a : ℕ} (c : Bool) : FourLetter a := (.inr true, c)

/-- The data of the rows in dimension four. -/
structure FourData (a : ℕ) where
  L : FourLetter a → 𝔽 ≃ₗᵢ[ℝ] 𝔽
  w : 𝔽
  e : 𝔽
  d : 𝔽
  δ : ℝ
  b : ℝ
  t : ℝ

namespace FourData

variable {a : ℕ} (D : FourData a)

/-- The translation parts. -/
noncomputable def shift : FourLetter a → 𝔽
  | (.inl _, _) => 0
  | (.inr false, false) => 0
  | (.inr false, true) => (D.t * D.b) • D.w
  | (.inr true, c) => D.t • ((cond c 1 (-1) : ℝ) • D.e + D.δ • D.d)

/-- The motion of a letter. -/
noncomputable def move (s : FourLetter a) : 𝔽 ≃ᵢ 𝔽 := (D.L s).toIsometryEquiv.trans (IsometryEquiv.addRight (D.shift s))

theorem move_apply (s : FourLetter a) (x : 𝔽) : D.move s x = D.L s x + D.shift s := rfl

/-- A directed edge of color C from a target `y` with exactly one inverse image `z` in `S` besides `y`. -/
structure Arrow (S : Set 𝔽) (c : Bool) (y z : 𝔽) : Prop where
  eq : D.move (lC c) z = y
  fst : y ∈ S
  snd : z ∈ S
  other : ∀ w, D.move (lC !c) w = y → w ∉ S

/-- A mark: the target `y` of row C has no inverse image in `S` besides `y`. -/
def Marked (S : Set 𝔽) (y : 𝔽) : Prop := y ∈ S ∧ ∀ c w, D.move (lC c) w = y → w ∉ S

/-- The target `y` of row B has no inverse image in `S` under the motion with a translation. -/
def Bare (S : Set 𝔽) (y : 𝔽) : Prop := y ∈ S ∧ ∀ w, D.move lS w = y → w ∉ S

end FourData

/-- The steps of a walk of forced choices: along a B edge in the direction of `R` or against it, and along a C edge in its direction
or against it. -/
inductive Kind
  | up
  | down
  | fwd (c : Bool)
  | bwd (c : Bool)

/-- The kinds that may follow each other in a walk that never goes straight back. -/
def Kind.Next : Kind → Kind → Prop
  | .up, .down => False
  | .down, .up => False
  | .bwd _, .fwd _ => False
  | .fwd c, .bwd c' => c' ≠ c
  | _, _ => True

namespace FourData

variable {a : ℕ} (D : FourData a)

/-- One step of a walk. -/
def StepAt (S : Set 𝔽) : Kind → 𝔽 → 𝔽 → Prop
  | .up, x, x' => D.L lR x = x' ∧ D.Bare S x'
  | .down, x, x' => D.L lR x' = x ∧ D.Bare S x
  | .fwd c, x, x' => D.Arrow S c x x'
  | .bwd c, x, x' => D.Arrow S c x' x

/-- A walk of forced choices that never goes straight back. -/
structure Walk (S : Set 𝔽) (l : ℕ) (x : ℕ → 𝔽) (k : ℕ → Kind) : Prop where
  mem : ∀ i ≤ l, x i ∈ S
  step : ∀ i < l, D.StepAt S (k i) (x i) (x (i + 1))
  next : ∀ i, i + 1 < l → (k i).Next (k (i + 1))

theorem Walk.mono {D : FourData a} {S : Set 𝔽} {l l' : ℕ} {x : ℕ → 𝔽} {k : ℕ → Kind} (h : D.Walk S l x k) (hl : l' ≤ l) :
    D.Walk S l' x k where
  mem i hi := h.mem i (hi.trans hl)
  step i hi := h.step i (by omega)
  next i hi := h.next i (by omega)

end FourData

section Settles

variable {a : ℕ} {Ω : Type*} {𝓤 : Filter Ω} {D : Ω → FourData a} {V : FourLetter a → 𝔽 ≃ₗᵢ[ℝ] 𝔽} {w₀ e₀ d₀ : 𝔽} {r : ℝ} {S : Set 𝔽}

/-- The data approach rotations `V` and vectors `w₀`, `e₀`, `d₀`, with `δ → 0`, `b / δ → 0` and `t < δ ^ 2`. -/
structure FourSettles (𝓤 : Filter Ω) (D : Ω → FourData a) (V : FourLetter a → 𝔽 ≃ₗᵢ[ℝ] 𝔽) (w₀ e₀ d₀ : 𝔽) : Prop where
  L : ∀ s x, Tendsto (fun ω => (D ω).L s x) 𝓤 (𝓝 (V s x))
  w : Tendsto (fun ω => (D ω).w) 𝓤 (𝓝 w₀)
  e : Tendsto (fun ω => (D ω).e) 𝓤 (𝓝 e₀)
  d : Tendsto (fun ω => (D ω).d) 𝓤 (𝓝 d₀)
  normE : ‖e₀‖ < 2
  normD : ‖d₀‖ < 4
  δ : Tendsto (fun ω => (D ω).δ) 𝓤 (𝓝 0)
  pos : ∀ᶠ ω in 𝓤, 0 < (D ω).δ
  t : ∀ᶠ ω in 𝓤, 0 < (D ω).t ∧ (D ω).t < (D ω).δ ^ 2
  b : ∀ᶠ ω in 𝓤, 0 < (D ω).b
  bδ : Tendsto (fun ω => (D ω).b / (D ω).δ) 𝓤 (𝓝 0)

theorem FourSettles.mono {𝓤' : Filter Ω} (h : FourSettles 𝓤 D V w₀ e₀ d₀) (h' : 𝓤' ≤ 𝓤) : FourSettles 𝓤' D V w₀ e₀ d₀ where
  L := fun s x => (h.L s x).mono_left h'
  w := h.w.mono_left h'
  e := h.e.mono_left h'
  d := h.d.mono_left h'
  normE := h.normE
  normD := h.normD
  δ := h.δ.mono_left h'
  pos := h.pos.filter_mono h'
  t := h.t.filter_mono h'
  b := h.b.filter_mono h'
  bδ := h.bδ.mono_left h'

variable (h : FourSettles 𝓤 D V w₀ e₀ d₀)
include h

theorem FourSettles.small : SmallScale 𝓤 (fun ω => (D ω).δ) (fun ω => (D ω).t) := ⟨h.δ, h.pos, h.t⟩

theorem FourSettles.tendsto_b : Tendsto (fun ω => (D ω).b) 𝓤 (𝓝 0) := by
  have h1 := h.bδ.mul h.δ
  rw [zero_mul] at h1
  refine h1.congr' ?_
  filter_upwards [h.pos] with ω h2
  exact div_mul_cancel₀ _ h2.ne'

/-- The translation parts tend to zero. -/
theorem FourSettles.shift (s : FourLetter a) : Tendsto (fun ω => (D ω).shift s) 𝓤 (𝓝 0) := by
  obtain ⟨j | _ | _, c⟩ := s
  · exact tendsto_const_nhds
  · cases c
    · exact tendsto_const_nhds
    · have h1 := (h.small.tendsto_scale.mul h.tendsto_b).smul h.w
      rwa [mul_zero, zero_smul] at h1
  · have h1 := h.small.tendsto_scale.smul ((h.e.const_smul (cond c 1 (-1) : ℝ)).add (h.δ.smul h.d))
    rwa [zero_smul] at h1

/-- The letters converge. -/
theorem FourSettles.letter (s : FourLetter a) : Settle 𝓤 (fun ω => (D ω).move s) (V s) := by
  intro z Z hz
  have h1 : Tendsto (fun ω => (D ω).L s (z ω)) 𝓤 (𝓝 (V s Z)) := by
    have h2 : Tendsto (fun ω => (D ω).L s (z ω) - (D ω).L s Z) 𝓤 (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact (tendsto_iff_norm_sub_tendsto_zero.1 hz).congr fun ω => by rw [← map_sub, LinearIsometryEquiv.norm_map]
    have h3 := h2.add (h.L s Z)
    rw [zero_add] at h3
    exact h3.congr fun ω => sub_add_cancel _ _
  have h2 := h1.add (h.shift s)
  rwa [add_zero] at h2

variable (hS : ∀ x ∈ S, ‖x‖ ≤ r) (hS' : ∀ x ∉ S, r ≤ ‖x‖) (hr : 0 ≤ r)
include hS hS' hr

/-- The depths at a C edge. -/
theorem FourSettles.arrow_depth {c : Bool} {y z : Ω → 𝔽} (hA : ∀ᶠ ω in 𝓤, (D ω).Arrow S c (y ω) (z ω)) :
    ∀ᶠ ω in 𝓤, DepthEdge (depth r (D ω).t (y ω)) (depth r (D ω).t (z ω)) ((cond c 1 (-1) : ℝ) * ⟪y ω, (D ω).e⟫) ⟪y ω, (D ω).d⟫
      (D ω).δ (D ω).t := by
  filter_upwards [hA, h.t, h.pos, h.small.le_one, h.e.norm.eventually_le_const h.normE, h.d.norm.eventually_le_const h.normD]
    with ω h1 h2 h3 h4 h5 h6
  refine depthEdge_of h2.1 hr (by cases c <;> simp) h5 h6 h3.le h4 ((D ω).L (lC c)) ((D ω).L (lC !c)) h1.eq (hS _ h1.fst)
    (hS _ h1.snd) fun w hw => hS' w (h1.other w ?_)
  rw [← hw]
  cases c <;> simp [FourData.move_apply, FourData.shift]

/-- The depth at a mark. -/
theorem FourSettles.mark_depth {y : Ω → 𝔽} (hM : ∀ᶠ ω in 𝓤, (D ω).Marked S (y ω)) :
    ∀ᶠ ω in 𝓤, DepthMark (depth r (D ω).t (y ω)) ⟪y ω, (D ω).e⟫ ⟪y ω, (D ω).d⟫ (D ω).δ (D ω).t := by
  filter_upwards [hM, h.t, h.pos, h.small.le_one, h.e.norm.eventually_le_const h.normE, h.d.norm.eventually_le_const h.normD]
    with ω h1 h2 h3 h4 h5 h6
  refine depthMark_of h2.1 hr h5 h6 h3.le h4 ((D ω).L (lC true)) ((D ω).L (lC false)) (hS _ h1.1)
    (fun w hw => hS' w (h1.2 true w ?_)) fun w hw => hS' w (h1.2 false w ?_)
  · rw [← hw]
    simp [FourData.move_apply, FourData.shift]
  · rw [← hw]
    simp [FourData.move_apply, FourData.shift]

/-- At a B edge the depth is at most of the order of `b`. -/
theorem FourSettles.bare_depth {y : Ω → 𝔽} (hB : ∀ᶠ ω in 𝓤, (D ω).Bare S (y ω)) :
    ∀ᶠ ω in 𝓤, 0 ≤ depth r (D ω).t (y ω) ∧
      depth r (D ω).t (y ω) ≤ (D ω).b * (-⟪y ω, (D ω).w⟫ + (D ω).t * (D ω).b * ‖(D ω).w‖ ^ 2 / 2) := by
  filter_upwards [hB, h.t] with ω h1 h2
  refine ⟨depth_nonneg h2.1 (hS _ h1.1), ?_⟩
  set D := D ω
  have h3 : D.L lS (((D.L lS).symm) (y ω - (D.t * D.b) • D.w)) + D.t • (D.b • D.w) = y ω := by
    rw [LinearIsometryEquiv.apply_symm_apply, smul_smul, sub_add_cancel]
  have h4 := depth_of_eq (r := r) h2.1 (D.L lS) h3
  have h5 := depth_nonpos h2.1 hr (hS' _ (h1.2 _ (by
    rw [FourData.move_apply]
    change _ + (D.t * D.b) • D.w = _
    rw [← smul_smul]
    exact h3)))
  rw [h4, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h5
  linarith

omit hS hS' hr in
/-- A bounded depth is small compared with `1 / t`, so the points tend to the sphere. -/
theorem FourSettles.norm_limit [𝓤.NeBot] {y : Ω → 𝔽} {Y : 𝔽} {C : ℝ} (hy : Tendsto y 𝓤 (𝓝 Y))
    (hC : ∀ᶠ ω in 𝓤, 0 ≤ depth r (D ω).t (y ω) ∧ depth r (D ω).t (y ω) ≤ C) : ‖Y‖ ^ 2 = r ^ 2 := by
  have h1 : Tendsto (fun ω => r ^ 2 - ‖y ω‖ ^ 2) 𝓤 (𝓝 (r ^ 2 - ‖Y‖ ^ 2)) := tendsto_const_nhds.sub (hy.norm.pow 2)
  have h2 : Tendsto (fun ω => C * (2 * (D ω).t)) 𝓤 (𝓝 (C * (2 * 0))) := (h.small.tendsto_scale.const_mul 2).const_mul C
  rw [mul_zero, mul_zero] at h2
  have h3 : ∀ᶠ ω in 𝓤, 0 ≤ r ^ 2 - ‖y ω‖ ^ 2 ∧ r ^ 2 - ‖y ω‖ ^ 2 ≤ C * (2 * (D ω).t) := by
    filter_upwards [hC, h.t] with ω h4 h5
    have h6 : 0 < 2 * (D ω).t := by linarith [h5.1]
    have h7 : r ^ 2 - ‖y ω‖ ^ 2 = depth r (D ω).t (y ω) * (2 * (D ω).t) := (div_mul_cancel₀ _ h6.ne').symm
    rw [h7]
    exact ⟨mul_nonneg h4.1 h6.le, mul_le_mul_of_nonneg_right h4.2 h6.le⟩
  have h4 : r ^ 2 - ‖Y‖ ^ 2 ≤ 0 := le_of_tendsto_of_tendsto h1 h2 (h3.mono fun _ hω => hω.2)
  have h5 : 0 ≤ r ^ 2 - ‖Y‖ ^ 2 := ge_of_tendsto h1 (h3.mono fun _ hω => hω.1)
  linarith

/-- **The limit of a B edge.** The limit lies on the sphere and on the lower side of `w₀`, and the depth is small compared with
`δ`. -/
theorem FourSettles.bare_limit [𝓤.NeBot] {y : Ω → 𝔽} {Y : 𝔽} (hB : ∀ᶠ ω in 𝓤, (D ω).Bare S (y ω)) (hy : Tendsto y 𝓤 (𝓝 Y)) :
    ⟪Y, w₀⟫ ≤ 0 ∧ ‖Y‖ ^ 2 = r ^ 2 ∧ Tendsto (fun ω => depth r (D ω).t (y ω) / (D ω).δ) 𝓤 (𝓝 0) := by
  have h1 := h.bare_depth hS hS' hr hB
  have h2 : Tendsto (fun ω => -⟪y ω, (D ω).w⟫ + (D ω).t * (D ω).b * ‖(D ω).w‖ ^ 2 / 2) 𝓤 (𝓝 (-⟪Y, w₀⟫ + 0 * 0 * ‖w₀‖ ^ 2 / 2)) :=
    (hy.inner h.w).neg.add (((h.small.tendsto_scale.mul h.tendsto_b).mul (h.w.norm.pow 2)).div_const 2)
  rw [zero_mul, zero_mul, zero_div, add_zero] at h2
  have h3 : ⟪Y, w₀⟫ ≤ 0 := by
    have h4 : 0 ≤ -⟪Y, w₀⟫ := by
      refine ge_of_tendsto h2 ?_
      filter_upwards [h1, h.b] with ω h5 h6
      by_contra h7
      have h8 := mul_neg_of_pos_of_neg h6 (not_le.1 h7)
      linarith [h5.1, h5.2]
    linarith
  have h4 : ∀ᶠ ω in 𝓤, 0 ≤ depth r (D ω).t (y ω) ∧ depth r (D ω).t (y ω) ≤ (D ω).b * (-⟪Y, w₀⟫ + 1) := by
    filter_upwards [h1, h.b, h2.eventually_le_const (show -⟪Y, w₀⟫ < -⟪Y, w₀⟫ + 1 by linarith)] with ω h5 h6 h7
    exact ⟨h5.1, h5.2.trans (mul_le_mul_of_nonneg_left h7 h6.le)⟩
  refine ⟨h3, h.norm_limit hy (C := -⟪Y, w₀⟫ + 1) ?_, ?_⟩
  · filter_upwards [h4, h.tendsto_b.eventually_le_const one_pos] with ω h5 h6
    refine ⟨h5.1, h5.2.trans ?_⟩
    have h7 : 0 ≤ -⟪Y, w₀⟫ + 1 := by linarith
    nlinarith
  · have h5 := h.bδ.mul_const (-⟪Y, w₀⟫ + 1)
    rw [zero_mul] at h5
    refine squeeze_zero' ?_ ?_ h5
    · filter_upwards [h4, h.pos] with ω h6 h7
      exact div_nonneg h6.1 h7.le
    · filter_upwards [h4, h.pos] with ω h6 h7
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h6.2 h7.le

end Settles

end Paper4
