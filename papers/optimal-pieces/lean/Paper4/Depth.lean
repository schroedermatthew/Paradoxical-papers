import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Paper 4: the depth of a point near the sphere (Sections 9.2 and 11.1)

For a motion `x ↦ U x + s v` with a small number `s` we measure the distance of `y` to the sphere of radius `r` by the depth
`(r ^ 2 - ‖y‖ ^ 2) / (2 s)`. The inverse image of `y` has the depth of `y` plus `⟨y, v⟩`, up to an error of the order of `s`. We
use this for the two vectors `v = ± e + δ d` of a row and pass to the limit `δ → 0`, `s < δ ^ 2`.
-/

namespace Paper4

open Filter Topology
open scoped Asymptotics RealInnerProductSpace

section Depth

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The depth of `y` below the sphere of radius `r`, for the scale `s`. -/
noncomputable def depth (r s : ℝ) (y : V) : ℝ := (r ^ 2 - ‖y‖ ^ 2) / (2 * s)

variable {r s δ : ℝ} {y z e d : V}

theorem depth_nonneg (hs : 0 < s) (hy : ‖y‖ ≤ r) : 0 ≤ depth r s y :=
  div_nonneg (sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) hy 2)) (by positivity)

theorem depth_nonpos (hs : 0 < s) (hr : 0 ≤ r) (hy : r ≤ ‖y‖) : depth r s y ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (pow_le_pow_left₀ hr hy 2)) (by positivity)

/-- The depth of an inverse image. -/
theorem depth_of_eq (hs : 0 < s) (U : V ≃ₗᵢ[ℝ] V) {v : V} (h : U z + s • v = y) :
    depth r s z = depth r s y + ⟪y, v⟫ - s / 2 * ‖v‖ ^ 2 := by
  have h1 : ‖z‖ ^ 2 = ‖y‖ ^ 2 - 2 * s * ⟪y, v⟫ + s ^ 2 * ‖v‖ ^ 2 := by
    have h2 : U z = y - s • v := eq_sub_of_add_eq h
    rw [← U.norm_map z, h2, norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  rw [depth, depth, h1]
  field_simp
  ring

theorem norm_sq_le {σ : ℝ} (hσ : |σ| ≤ 1) (he : ‖e‖ ≤ 2) (hd : ‖d‖ ≤ 4) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    ‖σ • e + δ • d‖ ^ 2 ≤ 36 := by
  have h1 : ‖σ • e + δ • d‖ ≤ 6 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hδ]
    have h2 : |σ| * ‖e‖ ≤ 1 * 2 := mul_le_mul hσ he (norm_nonneg _) zero_le_one
    have h3 : δ * ‖d‖ ≤ 1 * 4 := mul_le_mul hδ' hd (norm_nonneg _) zero_le_one
    linarith
  calc ‖σ • e + δ • d‖ ^ 2 ≤ 6 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = 36 := by norm_num

/-- The inequalities for a directed edge. Here `hy` and `hz` are the depths of its ends, and `a` and `b` stand for the products of
the target with the vector of the available label and with `d`. -/
structure DepthEdge (hy hz a b δ s : ℝ) : Prop where
  lower : hy + a + δ * b - 18 * s ≤ hz
  upper : hz ≤ hy + a + δ * b
  other : hy - a + δ * b ≤ 18 * s
  nonneg_fst : 0 ≤ hy
  nonneg_snd : 0 ≤ hz

/-- The inequalities for a mark. -/
structure DepthMark (hy a b δ s : ℝ) : Prop where
  plus : hy + a + δ * b ≤ 18 * s
  minus : hy - a + δ * b ≤ 18 * s
  nonneg : 0 ≤ hy

theorem depthEdge_of (hs : 0 < s) (hr : 0 ≤ r) {σ : ℝ} (hσ : |σ| ≤ 1) (he : ‖e‖ ≤ 2) (hd : ‖d‖ ≤ 4) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (U U' : V ≃ₗᵢ[ℝ] V) (h : U z + s • (σ • e + δ • d) = y) (hy : ‖y‖ ≤ r) (hz : ‖z‖ ≤ r)
    (h' : ∀ w, U' w + s • ((-σ) • e + δ • d) = y → r ≤ ‖w‖) :
    DepthEdge (depth r s y) (depth r s z) (σ * ⟪y, e⟫) ⟪y, d⟫ δ s := by
  have h1 := depth_of_eq (r := r) hs U h
  have h2 := norm_sq_le (e := e) (d := d) hσ he hd hδ hδ'
  have h3 : U' (U'.symm (y - s • ((-σ) • e + δ • d))) + s • ((-σ) • e + δ • d) = y := by
    rw [LinearIsometryEquiv.apply_symm_apply, sub_add_cancel]
  have h4 := depth_of_eq (r := r) hs U' h3
  have h5 := depth_nonpos hs hr (h' _ h3)
  have h6 := norm_sq_le (e := e) (d := d) (σ := -σ) (by rwa [abs_neg]) he hd hδ hδ'
  rw [inner_add_right, inner_smul_right, inner_smul_right] at h1 h4
  have h7 : 0 ≤ ‖σ • e + δ • d‖ ^ 2 := sq_nonneg _
  refine ⟨?_, ?_, ?_, depth_nonneg hs hy, depth_nonneg hs hz⟩ <;> nlinarith

theorem depthMark_of (hs : 0 < s) (hr : 0 ≤ r) (he : ‖e‖ ≤ 2) (hd : ‖d‖ ≤ 4) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (U U' : V ≃ₗᵢ[ℝ] V) (hy : ‖y‖ ≤ r) (h : ∀ w, U w + s • ((1 : ℝ) • e + δ • d) = y → r ≤ ‖w‖)
    (h' : ∀ w, U' w + s • ((-1 : ℝ) • e + δ • d) = y → r ≤ ‖w‖) : DepthMark (depth r s y) ⟪y, e⟫ ⟪y, d⟫ δ s := by
  have key : ∀ (σ : ℝ), |σ| ≤ 1 → ∀ U : V ≃ₗᵢ[ℝ] V, (∀ w, U w + s • (σ • e + δ • d) = y → r ≤ ‖w‖) →
      depth r s y + σ * ⟪y, e⟫ + δ * ⟪y, d⟫ ≤ 18 * s := by
    intro σ hσ U h
    have h3 : U (U.symm (y - s • (σ • e + δ • d))) + s • (σ • e + δ • d) = y := by
      rw [LinearIsometryEquiv.apply_symm_apply, sub_add_cancel]
    have h4 := depth_of_eq (r := r) hs U h3
    have h5 := depth_nonpos hs hr (h _ h3)
    have h6 := norm_sq_le (e := e) (d := d) hσ he hd hδ hδ'
    rw [inner_add_right, inner_smul_right, inner_smul_right] at h4
    nlinarith
  have h1 := key 1 (by rw [abs_one]) U h
  have h2 := key (-1) (by rw [abs_neg, abs_one]) U' h'
  exact ⟨by linarith, by linarith, depth_nonneg hs hy⟩

end Depth

section Limits

variable {Ω : Type*} {𝓤 : Filter Ω} [𝓤.NeBot] {hy hz a b a' b' δ s : Ω → ℝ} {α β α' β' : ℝ}

/-- The size of the parameters. -/
structure SmallScale (𝓤 : Filter Ω) (δ s : Ω → ℝ) : Prop where
  tendsto : Tendsto δ 𝓤 (𝓝 0)
  pos : ∀ᶠ ω in 𝓤, 0 < δ ω
  scale : ∀ᶠ ω in 𝓤, 0 < s ω ∧ s ω < δ ω ^ 2

omit [𝓤.NeBot] in
theorem SmallScale.tendsto_scale (h : SmallScale 𝓤 δ s) : Tendsto s 𝓤 (𝓝 0) := by
  have h1 : Tendsto (fun ω => δ ω ^ 2) 𝓤 (𝓝 0) := by simpa using h.tendsto.pow 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (h.scale.mono fun _ hω => hω.1.le)
    (h.scale.mono fun _ hω => hω.2.le)

omit [𝓤.NeBot] in
theorem SmallScale.le_one (h : SmallScale 𝓤 δ s) : ∀ᶠ ω in 𝓤, δ ω ≤ 1 := h.tendsto.eventually_le_const one_pos

/-- The available label points inward in the limit. -/
theorem edge_sign (hs : SmallScale 𝓤 δ s) (h : ∀ᶠ ω in 𝓤, DepthEdge (hy ω) (hz ω) (a ω) (b ω) (δ ω) (s ω))
    (ha : Tendsto a 𝓤 (𝓝 α)) (hb : Tendsto b 𝓤 (𝓝 β)) : 0 ≤ α := by
  have h1 : Tendsto (fun ω => δ ω * b ω - 18 * s ω) 𝓤 (𝓝 (0 * β - 18 * 0)) :=
    (hs.tendsto.mul hb).sub (hs.tendsto_scale.const_mul 18)
  rw [zero_mul, mul_zero, sub_zero] at h1
  refine le_of_tendsto_of_tendsto h1 ha ?_
  filter_upwards [h] with ω hω
  linarith [hω.other, hω.nonneg_fst]

/-- The depths at the ends of an edge are bounded. -/
theorem edge_bounded (hs : SmallScale 𝓤 δ s) (h : ∀ᶠ ω in 𝓤, DepthEdge (hy ω) (hz ω) (a ω) (b ω) (δ ω) (s ω))
    (ha : Tendsto a 𝓤 (𝓝 α)) (hb : Tendsto b 𝓤 (𝓝 β)) : ∃ C, ∀ᶠ ω in 𝓤, hy ω ≤ C ∧ hz ω ≤ C := by
  have h1 : Tendsto (fun ω => a ω - δ ω * b ω + 18 * s ω) 𝓤 (𝓝 (α - 0 * β + 18 * 0)) :=
    (ha.sub (hs.tendsto.mul hb)).add (hs.tendsto_scale.const_mul 18)
  have h2 : Tendsto (fun ω => 2 * a ω + 18 * s ω) 𝓤 (𝓝 (2 * α + 18 * 0)) :=
    (ha.const_mul 2).add (hs.tendsto_scale.const_mul 18)
  refine ⟨max (α - 0 * β + 18 * 0 + 1) (2 * α + 18 * 0 + 1), ?_⟩
  filter_upwards [h, h1.eventually_le_const (lt_add_one _), h2.eventually_le_const (lt_add_one _)] with ω hω h3 h4
  constructor
  · exact le_max_of_le_left (by linarith [hω.other])
  · exact le_max_of_le_right (by linarith [hω.other, hω.upper])

omit [𝓤.NeBot] in
/-- **Shallow points.** If the depth in a later row is bounded, then the depth in an earlier row is `O(δ ^ 3)`. -/
theorem shallow_of_bounded (hpos : ∀ᶠ ω in 𝓤, 0 < δ ω) {ρ : Ω → ℝ} {C : ℝ} (h : ∀ᶠ ω in 𝓤, 0 ≤ hy ω ∧ hy ω ≤ C)
    (hρ : ∀ᶠ ω in 𝓤, 0 ≤ ρ ω ∧ ρ ω ≤ δ ω ^ 3) : (fun ω => hy ω * ρ ω) =O[𝓤] fun ω => δ ω ^ 3 := by
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [h, hρ, hpos] with ω h2 h3 h4
  rw [Real.norm_of_nonneg (mul_nonneg h2.1 h3.1), Real.norm_of_nonneg (pow_pos h4 3).le]
  exact mul_le_mul h2.2 h3.2 h3.1 (h2.1.trans h2.2)

omit [𝓤.NeBot] in
/-- A depth of the order `δ ^ 3` stays small after division by `δ`. -/
theorem tendsto_div_of_shallow (hδ : Tendsto δ 𝓤 (𝓝 0)) (h : hy =O[𝓤] fun ω => δ ω ^ 3) : Tendsto (fun ω => hy ω / δ ω) 𝓤 (𝓝 0) :=
  (h.trans_isLittleO ((Asymptotics.isLittleO_pow_id (by norm_num)).comp_tendsto hδ)).tendsto_div_nhds_zero

/-- **An edge that ends in a shallow point** starts at a point with the phase of its row. Here it is enough that the depth of the end is small
compared with `δ`. -/
theorem edge_shallow (hs : SmallScale 𝓤 δ s) (h : ∀ᶠ ω in 𝓤, DepthEdge (hy ω) (hz ω) (a ω) (b ω) (δ ω) (s ω))
    (ha : Tendsto a 𝓤 (𝓝 α)) (hb : Tendsto b 𝓤 (𝓝 β)) (hz0 : Tendsto (fun ω => hz ω / δ ω) 𝓤 (𝓝 0)) : α = 0 ∧ β ≤ 0 := by
  have h0 : Tendsto hz 𝓤 (𝓝 0) := by
    have h1 := hz0.mul hs.tendsto
    rw [zero_mul] at h1
    refine h1.congr' (hs.pos.mono fun ω hω => ?_)
    exact div_mul_cancel₀ _ hω.ne'
  constructor
  · refine le_antisymm ?_ (edge_sign hs h ha hb)
    have h1 : Tendsto (fun ω => hz ω - δ ω * b ω + 18 * s ω) 𝓤 (𝓝 (0 - 0 * β + 18 * 0)) :=
      (h0.sub (hs.tendsto.mul hb)).add (hs.tendsto_scale.const_mul 18)
    rw [zero_mul, mul_zero, sub_zero, add_zero] at h1
    refine le_of_tendsto_of_tendsto ha h1 ?_
    filter_upwards [h] with ω hω
    linarith [hω.lower, hω.nonneg_fst]
  · have h1 : Tendsto (fun ω => hz ω / δ ω + 36 * δ ω) 𝓤 (𝓝 (0 + 36 * 0)) := hz0.add (hs.tendsto.const_mul 36)
    rw [mul_zero, add_zero] at h1
    have h2 := le_of_tendsto_of_tendsto (hb.const_mul 2) h1 (by
      filter_upwards [h, hs.pos, hs.scale] with ω hω h3 h4
      have h5 : 2 * b ω * δ ω ≤ hz ω + 36 * δ ω ^ 2 := by linarith [hω.lower, hω.other, hω.nonneg_fst]
      rw [← sub_le_iff_le_add, le_div_iff₀ h3]
      nlinarith)
    linarith

/-- **A mark** has the phase of its row, and its depth is bounded. -/
theorem mark_limit (hs : SmallScale 𝓤 δ s) (h : ∀ᶠ ω in 𝓤, DepthMark (hy ω) (a ω) (b ω) (δ ω) (s ω))
    (ha : Tendsto a 𝓤 (𝓝 α)) (hb : Tendsto b 𝓤 (𝓝 β)) : α = 0 ∧ β ≤ 0 ∧ ∃ C, ∀ᶠ ω in 𝓤, hy ω ≤ C := by
  have h1 : Tendsto (fun ω => 18 * s ω - δ ω * b ω) 𝓤 (𝓝 (18 * 0 - 0 * β)) :=
    (hs.tendsto_scale.const_mul 18).sub (hs.tendsto.mul hb)
  rw [zero_mul, mul_zero, sub_zero] at h1
  have h2 : α ≤ 0 := le_of_tendsto_of_tendsto ha h1 (h.mono fun ω hω => by
    have := hω.plus
    have := hω.nonneg
    simp only
    linarith)
  have h3 : -α ≤ 0 := le_of_tendsto_of_tendsto ha.neg h1 (h.mono fun ω hω => by
    have := hω.minus
    have := hω.nonneg
    simp only
    linarith)
  refine ⟨by linarith, ?_, 1, ?_⟩
  · have h4 : Tendsto (fun ω => 18 * δ ω) 𝓤 (𝓝 (18 * 0)) := hs.tendsto.const_mul 18
    rw [mul_zero] at h4
    refine le_of_tendsto_of_tendsto hb h4 ?_
    filter_upwards [h, hs.pos, hs.scale] with ω hω h5 h6
    have h7 : δ ω * b ω ≤ 18 * δ ω ^ 2 := by linarith [hω.plus, hω.minus, hω.nonneg]
    by_contra h8
    rw [not_le] at h8
    nlinarith
  · filter_upwards [h, h1.eventually_le_const one_pos] with ω hω h4
    linarith [hω.plus, hω.minus]

/-- **An edge that ends in a mark** of its own row. -/
theorem edge_enter (hs : SmallScale 𝓤 δ s) (h : ∀ᶠ ω in 𝓤, DepthEdge (hy ω) (hz ω) (a ω) (b ω) (δ ω) (s ω))
    (h' : ∀ᶠ ω in 𝓤, DepthMark (hz ω) (a' ω) (b' ω) (δ ω) (s ω)) (ha : Tendsto a 𝓤 (𝓝 α)) (hb : Tendsto b 𝓤 (𝓝 β))
    (hb' : Tendsto b' 𝓤 (𝓝 β')) : α = 0 ∧ 2 * β + β' ≤ 0 := by
  constructor
  · refine le_antisymm ?_ (edge_sign hs h ha hb)
    have h1 : Tendsto (fun ω => 36 * s ω - δ ω * b' ω - δ ω * b ω) 𝓤 (𝓝 (36 * 0 - 0 * β' - 0 * β)) :=
      ((hs.tendsto_scale.const_mul 36).sub (hs.tendsto.mul hb')).sub (hs.tendsto.mul hb)
    rw [zero_mul, zero_mul, mul_zero, sub_zero, sub_zero] at h1
    refine le_of_tendsto_of_tendsto ha h1 ?_
    filter_upwards [h, h'] with ω hω hω'
    linarith [hω.lower, hω.nonneg_fst, hω'.plus, hω'.minus]
  · have h4 : Tendsto (fun ω => 54 * δ ω) 𝓤 (𝓝 (54 * 0)) := hs.tendsto.const_mul 54
    rw [mul_zero] at h4
    refine le_of_tendsto_of_tendsto ((hb.const_mul 2).add hb') h4 ?_
    filter_upwards [h, h', hs.pos, hs.scale] with ω hω hω' h5 h6
    have h7 : δ ω * (2 * b ω + b' ω) ≤ 54 * δ ω ^ 2 := by
      linarith [hω.lower, hω.other, hω.nonneg_fst, hω'.plus, hω'.minus]
    by_contra h8
    rw [not_le] at h8
    nlinarith

end Limits

end Paper4
