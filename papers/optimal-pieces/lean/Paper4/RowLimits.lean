import Paper4.LimitWalk
import Paper4.Depth
import Paper4.QuaternionRotations

/-!
# Paper 4: the rows in dimension three and their limits (Section 11.1)

Row `i` has the identity and the motions `x ↦ U x + t δ ^ (3 i) (± e + δ d)`. We let the data tend to rotations about one axis
and to vectors `(cos φ, sin φ, 1)` and `(- sin φ, cos φ, 0)`, with `δ → 0` and `t < δ ^ 2`.
-/

namespace Paper4

open Filter Topology Real
open scoped Asymptotics RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

section Reference

/-- The vector `(cos a, sin a, 1)`. -/
noncomputable def refE (a : ℝ) : 𝔼 := !₂[cos a, sin a, 1]

/-- The vector `(- sin a, cos a, 0)`. -/
noncomputable def refD (a : ℝ) : 𝔼 := !₂[-sin a, cos a, 0]

theorem inner_refE (x : 𝔼) (a : ℝ) : ⟪x, refE a⟫ = wave x a := by
  rw [PiLp.inner_apply, Fin.sum_univ_three, wave]
  simp [refE]
  ring

theorem inner_refD (x : 𝔼) (a : ℝ) : ⟪x, refD a⟫ = dwave x a := by
  rw [PiLp.inner_apply, Fin.sum_univ_three, dwave]
  simp [refD]
  ring

theorem norm_refE_lt (a : ℝ) : ‖refE a‖ < 2 := by
  have h1 : ‖refE a‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [refE]
    linarith [sin_sq_add_cos_sq a]
  nlinarith [norm_nonneg (refE a)]

theorem norm_refD_lt (a : ℝ) : ‖refD a‖ < 4 := by
  have h1 : ‖refD a‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [refD]
  nlinarith [norm_nonneg (refD a)]

/-- The rotation through `a` about the third axis. -/
noncomputable def turnBy (a : ℝ) : 𝔼 ≃ₗᵢ[ℝ] 𝔼 := rotQ (axisQ a)

theorem turnBy_apply (a : ℝ) (x : 𝔼) : turnBy a x = !₂[cos a * x 0 - sin a * x 1, sin a * x 0 + cos a * x 1, x 2] :=
  rotQ_axisQ a x

theorem turnBy_add (a b : ℝ) (x : 𝔼) : turnBy (a + b) x = turnBy a (turnBy b x) := by
  rw [turnBy_apply, turnBy_apply, turnBy_apply, cos_add, sin_add]
  ext i
  fin_cases i
  · simp
    ring
  · simp
    ring
  · simp

theorem turnBy_zero (x : 𝔼) : turnBy 0 x = x := by
  rw [turnBy_apply]
  ext i
  fin_cases i <;> simp

theorem wave_turnBy (x : 𝔼) (a b : ℝ) : wave (turnBy (-b) x) a = wave x (a + b) := by
  rw [turnBy_apply, wave, wave, cos_neg, sin_neg, cos_add, sin_add]
  simp
  ring

theorem dwave_turnBy (x : 𝔼) (a b : ℝ) : dwave (turnBy (-b) x) a = dwave x (a + b) := by
  rw [turnBy_apply, dwave, dwave, cos_neg, sin_neg, cos_add, sin_add]
  simp
  ring

end Reference

/-- The data of the rows in dimension three. -/
structure RowData (m : ℕ) where
  U : Fin m → Bool → 𝔼 ≃ₗᵢ[ℝ] 𝔼
  e : Fin m → 𝔼
  d : Fin m → 𝔼
  δ : ℝ
  t : ℝ

namespace RowData

variable {m : ℕ} (D : RowData m)

/-- The size of the translations in row `i`. -/
def scale (i : Fin m) : ℝ := D.t * D.δ ^ (3 * (i : ℕ))

/-- The direction of a translation: `e + δ d` for `true` and `-e + δ d` for `false`. -/
noncomputable def vec (i : Fin m) (b : Bool) : 𝔼 := (cond b 1 (-1) : ℝ) • D.e i + D.δ • D.d i

/-- The motions of row `i` besides the identity. -/
noncomputable def act (i : Fin m) (b : Bool) (x : 𝔼) : 𝔼 := D.U i b x + D.scale i • D.vec i b

/-- A directed edge from a target `y` with exactly one inverse image `z` in `S` besides `y`. -/
structure Arrow (S : Set 𝔼) (i : Fin m) (b : Bool) (y z : 𝔼) : Prop where
  eq : D.act i b z = y
  fst : y ∈ S
  snd : z ∈ S
  other : ∀ w, D.act i (!b) w = y → w ∉ S

/-- A mark of color `i`: the target `y` of row `i` has no inverse image in `S` besides `y`. -/
def Marked (S : Set 𝔼) (i : Fin m) (y : 𝔼) : Prop := y ∈ S ∧ ∀ b w, D.act i b w = y → w ∉ S

/-- A walk of forced choices that never goes straight back. -/
structure Walk (S : Set 𝔼) (l : ℕ) (x : ℕ → 𝔼) (c : ℕ → Fin m) (b f : ℕ → Bool) : Prop where
  fwd : ∀ k < l, f k = true → D.Arrow S (c k) (b k) (x k) (x (k + 1))
  bwd : ∀ k < l, f k = false → D.Arrow S (c k) (b k) (x (k + 1)) (x k)
  turn : ∀ k, k + 1 < l → c (k + 1) = c k → f k = false → f (k + 1) = false
  meet : ∀ k, k + 1 < l → c (k + 1) = c k → f k = true → f (k + 1) = false → b (k + 1) = !b k

theorem Walk.mono {D : RowData m} {S : Set 𝔼} {l l' : ℕ} {x : ℕ → 𝔼} {c : ℕ → Fin m} {b f : ℕ → Bool} (h : D.Walk S l x c b f)
    (hl : l' ≤ l) : D.Walk S l' x c b f where
  fwd := fun k hk => h.fwd k (by omega)
  bwd := fun k hk => h.bwd k (by omega)
  turn := fun k hk => h.turn k (by omega)
  meet := fun k hk => h.meet k (by omega)

end RowData

section Approach

variable {m : ℕ} {Ω : Type*} {𝓤 : Filter Ω} {D : Ω → RowData m} {γ φ : Fin m → ℝ} {r : ℝ}

/-- The data approach the reference data. -/
structure Approach (𝓤 : Filter Ω) (D : Ω → RowData m) (γ φ : Fin m → ℝ) : Prop where
  U : ∀ i b x, Tendsto (fun ω => (D ω).U i b x) 𝓤 (𝓝 (turnBy (cond b 2 1 * γ i) x))
  e : ∀ i, Tendsto (fun ω => (D ω).e i) 𝓤 (𝓝 (refE (φ i)))
  d : ∀ i, Tendsto (fun ω => (D ω).d i) 𝓤 (𝓝 (refD (φ i)))
  δ : Tendsto (fun ω => (D ω).δ) 𝓤 (𝓝 0)
  pos : ∀ᶠ ω in 𝓤, 0 < (D ω).δ
  t : ∀ᶠ ω in 𝓤, 0 < (D ω).t ∧ (D ω).t < (D ω).δ ^ 2

theorem Approach.mono {𝓤' : Filter Ω} (h : Approach 𝓤 D γ φ) (h' : 𝓤' ≤ 𝓤) : Approach 𝓤' D γ φ where
  U := fun i b x => (h.U i b x).mono_left h'
  e := fun i => (h.e i).mono_left h'
  d := fun i => (h.d i).mono_left h'
  δ := h.δ.mono_left h'
  pos := h.pos.filter_mono h'
  t := h.t.filter_mono h'

theorem Approach.le_one (h : Approach 𝓤 D γ φ) : ∀ᶠ ω in 𝓤, (D ω).δ ≤ 1 := h.δ.eventually_le_const one_pos

theorem Approach.small (h : Approach 𝓤 D γ φ) (i : Fin m) :
    SmallScale 𝓤 (fun ω => (D ω).δ) (fun ω => (D ω).scale i) := by
  refine ⟨h.δ, h.pos, ?_⟩
  filter_upwards [h.pos, h.t, h.le_one] with ω h1 h2 h3
  refine ⟨mul_pos h2.1 (pow_pos h1 _), lt_of_le_of_lt ?_ h2.2⟩
  exact mul_le_of_le_one_right h2.1.le (pow_le_one₀ h1.le h3)

theorem Approach.norm_e (h : Approach 𝓤 D γ φ) (i : Fin m) : ∀ᶠ ω in 𝓤, ‖(D ω).e i‖ ≤ 2 :=
  (h.e i).norm.eventually_le_const (norm_refE_lt _)

theorem Approach.norm_d (h : Approach 𝓤 D γ φ) (i : Fin m) : ∀ᶠ ω in 𝓤, ‖(D ω).d i‖ ≤ 4 :=
  (h.d i).norm.eventually_le_const (norm_refD_lt _)

/-- The motions converge to rotations about the axis. -/
theorem Approach.act (h : Approach 𝓤 D γ φ) (i : Fin m) (b : Bool) {z : Ω → 𝔼} {Z : 𝔼} (hz : Tendsto z 𝓤 (𝓝 Z)) :
    Tendsto (fun ω => (D ω).act i b (z ω)) 𝓤 (𝓝 (turnBy (cond b 2 1 * γ i) Z)) := by
  have h1 : Tendsto (fun ω => (D ω).U i b (z ω)) 𝓤 (𝓝 (turnBy (cond b 2 1 * γ i) Z)) := by
    have h2 : Tendsto (fun ω => (D ω).U i b (z ω) - (D ω).U i b Z) 𝓤 (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h3 := tendsto_iff_norm_sub_tendsto_zero.1 hz
      exact h3.congr fun ω => by rw [← map_sub, LinearIsometryEquiv.norm_map]
    have h4 := h2.add (h.U i b Z)
    rw [zero_add] at h4
    exact h4.congr fun ω => sub_add_cancel _ _
  have h2 : Tendsto (fun ω => (D ω).scale i • (D ω).vec i b) 𝓤 (𝓝 ((0 : ℝ) • ((cond b 1 (-1) : ℝ) • refE (φ i) + (0 : ℝ) • refD (φ i)))) :=
    (h.small i).tendsto_scale.smul (((h.e i).const_smul _).add (h.δ.smul (h.d i)))
  rw [zero_smul] at h2
  have h3 := h1.add h2
  rwa [add_zero] at h3

variable {S : Set 𝔼} (hS : ∀ x ∈ S, ‖x‖ ≤ r) (hS' : ∀ x ∉ S, r ≤ ‖x‖) (hr : 0 ≤ r)

include hS hS' hr in
/-- The depths at a directed edge. -/
theorem Approach.arrow_depth (h : Approach 𝓤 D γ φ) {i : Fin m} {b : Bool} {y z : Ω → 𝔼}
    (hA : ∀ᶠ ω in 𝓤, (D ω).Arrow S i b (y ω) (z ω)) :
    ∀ᶠ ω in 𝓤, DepthEdge (depth r ((D ω).scale i) (y ω)) (depth r ((D ω).scale i) (z ω))
      ((cond b 1 (-1) : ℝ) * ⟪y ω, (D ω).e i⟫) ⟪y ω, (D ω).d i⟫ (D ω).δ ((D ω).scale i) := by
  filter_upwards [hA, (h.small i).scale, h.pos, h.le_one, h.norm_e i, h.norm_d i] with ω h1 h2 h3 h4 h5 h6
  refine depthEdge_of h2.1 hr (by cases b <;> simp) h5 h6 h3.le h4 ((D ω).U i b) ((D ω).U i (!b)) h1.eq (hS _ h1.fst) (hS _ h1.snd)
    fun w hw => hS' w (h1.other w ?_)
  rw [← hw]
  cases b <;> simp [RowData.act, RowData.vec]

include hS hS' hr in
/-- The depth at a mark. -/
theorem Approach.mark_depth (h : Approach 𝓤 D γ φ) {i : Fin m} {y : Ω → 𝔼} (hM : ∀ᶠ ω in 𝓤, (D ω).Marked S i (y ω)) :
    ∀ᶠ ω in 𝓤, DepthMark (depth r ((D ω).scale i) (y ω)) ⟪y ω, (D ω).e i⟫ ⟪y ω, (D ω).d i⟫ (D ω).δ ((D ω).scale i) := by
  filter_upwards [hM, (h.small i).scale, h.pos, h.le_one, h.norm_e i, h.norm_d i] with ω h1 h2 h3 h4 h5 h6
  refine depthMark_of h2.1 hr h5 h6 h3.le h4 ((D ω).U i true) ((D ω).U i false) (hS _ h1.1)
    (fun w hw => hS' w (h1.2 true w ?_)) fun w hw => hS' w (h1.2 false w ?_)
  · rw [← hw]
    simp [RowData.act, RowData.vec]
  · rw [← hw]
    simp [RowData.act, RowData.vec]

/-- The ends of an edge converge to points that differ by a rotation. -/
theorem Approach.arrow_limit [𝓤.NeBot] (h : Approach 𝓤 D γ φ) {i : Fin m} {b : Bool} {y z : Ω → 𝔼} {Y Z : 𝔼}
    (hA : ∀ᶠ ω in 𝓤, (D ω).Arrow S i b (y ω) (z ω)) (hy : Tendsto y 𝓤 (𝓝 Y)) (hz : Tendsto z 𝓤 (𝓝 Z)) :
    Y = turnBy (cond b 2 1 * γ i) Z :=
  tendsto_nhds_unique hy ((h.act i b hz).congr' (hA.mono fun _ hω => hω.eq))

theorem Approach.inner_e (h : Approach 𝓤 D γ φ) (i : Fin m) {y : Ω → 𝔼} {Y : 𝔼} (hy : Tendsto y 𝓤 (𝓝 Y)) :
    Tendsto (fun ω => ⟪y ω, (D ω).e i⟫) 𝓤 (𝓝 (wave Y (φ i))) := by
  rw [← inner_refE]
  exact hy.inner (h.e i)

theorem Approach.inner_d (h : Approach 𝓤 D γ φ) (i : Fin m) {y : Ω → 𝔼} {Y : 𝔼} (hy : Tendsto y 𝓤 (𝓝 Y)) :
    Tendsto (fun ω => ⟪y ω, (D ω).d i⟫) 𝓤 (𝓝 (dwave Y (φ i))) := by
  rw [← inner_refD]
  exact hy.inner (h.d i)

/-- The depths in different rows. -/
theorem depth_change {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) {i j : ℕ} (hij : i ≤ j) (y : 𝔼) :
    depth r (t * δ ^ (3 * i)) y = depth r (t * δ ^ (3 * j)) y * δ ^ (3 * (j - i)) := by
  have h1 : δ ^ (3 * j) = δ ^ (3 * i) * δ ^ (3 * (j - i)) := by
    rw [← pow_add]
    congr 1
    omega
  rw [depth, depth, h1]
  have h2 : 0 < δ ^ (3 * i) := pow_pos hδ _
  have h3 : 0 < δ ^ (3 * (j - i)) := pow_pos hδ _
  field_simp

/-- A point is **shallow** in row `i` if its depth there is `O(δ ^ 3)`. -/
def Shallow (𝓤 : Filter Ω) (D : Ω → RowData m) (r : ℝ) (i : Fin m) (y : Ω → 𝔼) : Prop :=
  (fun ω => depth r ((D ω).scale i) (y ω)) =O[𝓤] fun ω => (D ω).δ ^ 3

/-- **Statement (74).** A point with bounded depth in row `j` is shallow in the earlier rows. -/
theorem Approach.shallow (h : Approach 𝓤 D γ φ) {i j : Fin m} (hij : i < j) {y : Ω → 𝔼} {C : ℝ}
    (hy : ∀ᶠ ω in 𝓤, 0 ≤ depth r ((D ω).scale j) (y ω) ∧ depth r ((D ω).scale j) (y ω) ≤ C) : Shallow 𝓤 D r i y := by
  have h1 := shallow_of_bounded h.pos (ρ := fun ω => (D ω).δ ^ (3 * ((j : ℕ) - i))) hy (by
    filter_upwards [h.pos, h.le_one] with ω h1 h2
    refine ⟨(pow_pos h1 _).le, pow_le_pow_of_le_one h1.le h2 ?_⟩
    have : (i : ℕ) < j := hij
    omega)
  refine h1.congr' ?_ EventuallyEq.rfl
  filter_upwards [h.pos, h.t] with ω h2 h3
  rw [RowData.scale, RowData.scale, depth_change h2 h3.1 (Fin.le_def.1 hij.le)]

/-- A point with bounded depth converges to the sphere. -/
theorem Approach.norm_limit [𝓤.NeBot] (h : Approach 𝓤 D γ φ) (j : Fin m) {y : Ω → 𝔼} {Y : 𝔼} {C : ℝ} (hy : Tendsto y 𝓤 (𝓝 Y))
    (hC : ∀ᶠ ω in 𝓤, 0 ≤ depth r ((D ω).scale j) (y ω) ∧ depth r ((D ω).scale j) (y ω) ≤ C) : ‖Y‖ ^ 2 = r ^ 2 := by
  have h1 : Tendsto (fun ω => r ^ 2 - ‖y ω‖ ^ 2) 𝓤 (𝓝 (r ^ 2 - ‖Y‖ ^ 2)) := tendsto_const_nhds.sub (hy.norm.pow 2)
  have h2 : Tendsto (fun ω => C * (2 * (D ω).scale j)) 𝓤 (𝓝 (C * (2 * 0))) := ((h.small j).tendsto_scale.const_mul 2).const_mul C
  rw [mul_zero, mul_zero] at h2
  have h3 : ∀ᶠ ω in 𝓤, 0 ≤ r ^ 2 - ‖y ω‖ ^ 2 ∧ r ^ 2 - ‖y ω‖ ^ 2 ≤ C * (2 * (D ω).scale j) := by
    filter_upwards [hC, (h.small j).scale] with ω h4 h5
    have h6 : 0 < 2 * (D ω).scale j := by linarith [h5.1]
    have h7 : r ^ 2 - ‖y ω‖ ^ 2 = depth r ((D ω).scale j) (y ω) * (2 * (D ω).scale j) := (div_mul_cancel₀ _ h6.ne').symm
    rw [h7]
    exact ⟨mul_nonneg h4.1 h6.le, mul_le_mul_of_nonneg_right h4.2 h6.le⟩
  have h4 : r ^ 2 - ‖Y‖ ^ 2 ≤ 0 := le_of_tendsto_of_tendsto h1 h2 (h3.mono fun _ hω => hω.2)
  have h5 : 0 ≤ r ^ 2 - ‖Y‖ ^ 2 := ge_of_tendsto h1 (h3.mono fun _ hω => hω.1)
  linarith

end Approach

end Paper4
