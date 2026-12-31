import Paper4.Lemma14
import Paper4.GeneralPosition

/-!
# Paper 4: marks near data in general position (Section 11.5)

We fix rotations `V` and vectors `E` in general position and let the data approach them, with `δ → 0` and `t < δ ^ 2`. Then
eventually different words of a given finite set move a mark to different points, and at most two of these points carry marks.
A limit of marks is orthogonal to `E i`, so three marks would give a nonzero vector orthogonal to three independent vectors.
-/

namespace Paper4

open Filter Topology
open scoped RealInnerProductSpace

section Settle

variable {Ω A X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {𝓤 : Filter Ω}

/-- The isometries `g ω` converge to `G`, also at moving points. -/
def Settle (𝓤 : Filter Ω) (g : Ω → X ≃ᵢ X) (G : X ≃ₗᵢ[ℝ] X) : Prop :=
  ∀ ⦃z : Ω → X⦄ ⦃Z : X⦄, Tendsto z 𝓤 (𝓝 Z) → Tendsto (fun ω => g ω (z ω)) 𝓤 (𝓝 (G Z))

theorem Settle.mul {g g' : Ω → X ≃ᵢ X} {G G' : X ≃ₗᵢ[ℝ] X} (h : Settle 𝓤 g G) (h' : Settle 𝓤 g' G') :
    Settle 𝓤 (fun ω => g ω * g' ω) (G * G') := fun _ _ hz => h (h' hz)

theorem Settle.inv {g : Ω → X ≃ᵢ X} {G : X ≃ₗᵢ[ℝ] X} (h : Settle 𝓤 g G) : Settle 𝓤 (fun ω => (g ω)⁻¹) G⁻¹ := by
  intro z Z hz
  rw [tendsto_iff_dist_tendsto_zero]
  have h1 : Tendsto (fun ω => dist (z ω) (g ω (G⁻¹ Z))) 𝓤 (𝓝 (dist Z (G (G⁻¹ Z)))) := hz.dist (h tendsto_const_nhds)
  have h2 : G (G⁻¹ Z) = Z := G.apply_symm_apply Z
  rw [h2, dist_self] at h1
  refine h1.congr fun ω => ?_
  rw [← (g ω).dist_eq ((g ω)⁻¹ (z ω)) (G⁻¹ Z)]
  exact congrArg₂ dist ((g ω).apply_symm_apply (z ω)).symm rfl

/-- If the letters converge, then every word converges. -/
theorem Settle.lift {g : Ω → A → X ≃ᵢ X} {G : A → X ≃ₗᵢ[ℝ] X} (h : ∀ a, Settle 𝓤 (fun ω => g ω a) (G a)) (w : FreeGroup A) :
    Settle 𝓤 (fun ω => FreeGroup.lift (g ω) w) (FreeGroup.lift G w) := by
  induction w using FreeGroup.induction_on with
  | one =>
    intro z Z hz
    simpa using hz
  | of a => simpa using h a
  | inv_of a ha => simpa using ha.inv
  | mul v w hv hw => simpa using hv.mul hw

end Settle

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

variable {m : ℕ} {Ω : Type*} {𝓤 : Filter Ω} {D : Ω → RowData m} {V : Fin m × Bool → 𝔼 ≃ₗᵢ[ℝ] 𝔼} {E F : Fin m → 𝔼} {r : ℝ} {S : Set 𝔼}

/-- The motion of a letter. -/
noncomputable def RowData.move (D : RowData m) (a : Fin m × Bool) : 𝔼 ≃ᵢ 𝔼 :=
  (D.U a.1 a.2).toIsometryEquiv.trans (IsometryEquiv.addRight (D.scale a.1 • D.vec a.1 a.2))

theorem RowData.move_apply (D : RowData m) (a : Fin m × Bool) (x : 𝔼) : D.move a x = D.act a.1 a.2 x := rfl

/-- The data approach the rotations `V` and the vectors `E` and `F`, with `δ → 0` and `t < δ ^ 2`. -/
structure Settles (𝓤 : Filter Ω) (D : Ω → RowData m) (V : Fin m × Bool → 𝔼 ≃ₗᵢ[ℝ] 𝔼) (E F : Fin m → 𝔼) : Prop where
  U : ∀ a x, Tendsto (fun ω => (D ω).U a.1 a.2 x) 𝓤 (𝓝 (V a x))
  e : ∀ i, Tendsto (fun ω => (D ω).e i) 𝓤 (𝓝 (E i))
  d : ∀ i, Tendsto (fun ω => (D ω).d i) 𝓤 (𝓝 (F i))
  normE : ∀ i, ‖E i‖ < 2
  normF : ∀ i, ‖F i‖ < 4
  δ : Tendsto (fun ω => (D ω).δ) 𝓤 (𝓝 0)
  pos : ∀ᶠ ω in 𝓤, 0 < (D ω).δ
  t : ∀ᶠ ω in 𝓤, 0 < (D ω).t ∧ (D ω).t < (D ω).δ ^ 2

theorem Settles.approach {γ φ : Fin m → ℝ}
    (h : Settles 𝓤 D (fun a => turnBy (cond a.2 2 1 * γ a.1)) (fun i => refE (φ i)) fun i => refD (φ i)) : Approach 𝓤 D γ φ where
  U := fun i b x => h.U (i, b) x
  e := h.e
  d := h.d
  δ := h.δ
  pos := h.pos
  t := h.t

theorem Settles.mono {𝓤' : Filter Ω} (h : Settles 𝓤 D V E F) (h' : 𝓤' ≤ 𝓤) : Settles 𝓤' D V E F where
  U := fun a x => (h.U a x).mono_left h'
  e := fun i => (h.e i).mono_left h'
  d := fun i => (h.d i).mono_left h'
  normE := h.normE
  normF := h.normF
  δ := h.δ.mono_left h'
  pos := h.pos.filter_mono h'
  t := h.t.filter_mono h'

theorem Settles.small (h : Settles 𝓤 D V E F) (i : Fin m) :
    SmallScale 𝓤 (fun ω => (D ω).δ) (fun ω => (D ω).scale i) := by
  refine ⟨h.δ, h.pos, ?_⟩
  filter_upwards [h.pos, h.t, h.δ.eventually_le_const one_pos] with ω h1 h2 h3
  refine ⟨mul_pos h2.1 (pow_pos h1 _), lt_of_le_of_lt ?_ h2.2⟩
  exact mul_le_of_le_one_right h2.1.le (pow_le_one₀ h1.le h3)

/-- The letters converge. -/
theorem Settles.letter (h : Settles 𝓤 D V E F) (a : Fin m × Bool) : Settle 𝓤 (fun ω => (D ω).move a) (V a) := by
  intro z Z hz
  have h1 : Tendsto (fun ω => (D ω).U a.1 a.2 (z ω)) 𝓤 (𝓝 (V a Z)) := by
    have h2 : Tendsto (fun ω => (D ω).U a.1 a.2 (z ω) - (D ω).U a.1 a.2 Z) 𝓤 (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact (tendsto_iff_norm_sub_tendsto_zero.1 hz).congr fun ω => by rw [← map_sub, LinearIsometryEquiv.norm_map]
    have h3 := h2.add (h.U a Z)
    rw [zero_add] at h3
    exact h3.congr fun ω => sub_add_cancel _ _
  have h2 : Tendsto (fun ω => (D ω).scale a.1 • (D ω).vec a.1 a.2) 𝓤
      (𝓝 ((0 : ℝ) • ((cond a.2 1 (-1) : ℝ) • E a.1 + (0 : ℝ) • F a.1))) :=
    (h.small a.1).tendsto_scale.smul (((h.e a.1).const_smul _).add (h.δ.smul (h.d a.1)))
  rw [zero_smul] at h2
  have h3 := h1.add h2
  rwa [add_zero] at h3

/-- A limit of marks is orthogonal to `E i`, and it is not the center. -/
theorem Settles.mark [𝓤.NeBot] (h : Settles 𝓤 D V E F) (hS : ∀ x ∈ S, ‖x‖ ≤ r) (hS' : ∀ x ∉ S, r ≤ ‖x‖) (hr : 0 < r) {i : Fin m}
    {y : Ω → 𝔼} {Y : 𝔼} (hM : ∀ᶠ ω in 𝓤, (D ω).Marked S i (y ω)) (hy : Tendsto y 𝓤 (𝓝 Y)) : ⟪Y, E i⟫ = 0 ∧ Y ≠ 0 := by
  have h1 : ∀ᶠ ω in 𝓤, DepthMark (depth r ((D ω).scale i) (y ω)) ⟪y ω, (D ω).e i⟫ ⟪y ω, (D ω).d i⟫ (D ω).δ ((D ω).scale i) := by
    filter_upwards [hM, (h.small i).scale, h.pos, h.δ.eventually_le_const one_pos, (h.e i).norm.eventually_le_const (h.normE i),
      (h.d i).norm.eventually_le_const (h.normF i)] with ω h1 h2 h3 h4 h5 h6
    refine depthMark_of h2.1 hr.le h5 h6 h3.le h4 ((D ω).U i true) ((D ω).U i false) (hS _ h1.1)
      (fun w hw => hS' w (h1.2 true w ?_)) fun w hw => hS' w (h1.2 false w ?_)
    · rw [← hw]
      simp [RowData.act, RowData.vec]
    · rw [← hw]
      simp [RowData.act, RowData.vec]
  obtain ⟨h2, -, C, h3⟩ := mark_limit (h.small i) h1 (hy.inner (h.e i)) (hy.inner (h.d i))
  refine ⟨h2, ?_⟩
  rintro rfl
  -- the depth is bounded, so the norms converge to `r`
  have h4 : Tendsto (fun ω => r ^ 2 - ‖y ω‖ ^ 2) 𝓤 (𝓝 (r ^ 2 - ‖(0 : 𝔼)‖ ^ 2)) := tendsto_const_nhds.sub (hy.norm.pow 2)
  have h5 : Tendsto (fun ω => C * (2 * (D ω).scale i)) 𝓤 (𝓝 (C * (2 * 0))) := ((h.small i).tendsto_scale.const_mul 2).const_mul C
  rw [mul_zero, mul_zero] at h5
  have h6 : r ^ 2 - ‖(0 : 𝔼)‖ ^ 2 ≤ 0 := by
    refine le_of_tendsto_of_tendsto h4 h5 ?_
    filter_upwards [h3, (h.small i).scale] with ω h7 h8
    have h9 : 0 < 2 * (D ω).scale i := by linarith [h8.1]
    have h10 : r ^ 2 - ‖y ω‖ ^ 2 = depth r ((D ω).scale i) (y ω) * (2 * (D ω).scale i) := (div_mul_cancel₀ _ h9.ne').symm
    rw [h10]
    exact mul_le_mul_of_nonneg_right h7 h9.le
  rw [norm_zero, zero_pow two_ne_zero, sub_zero] at h6
  exact absurd (pow_pos hr 2) (not_lt.2 h6)

variable {𝓕 : Filter Ω} {G G' : Set (FreeGroup (Fin m × Bool))}

/-- Eventually different words of a finite set move a mark to different points. -/
theorem Settles.words (h : Settles 𝓕 D V E F) (hV : InGeneralPosition V E G')
    (hG' : ∀ g ∈ G, ∀ g' ∈ G, ∀ k : Fin 3, (g'⁻¹ * g) ^ (k : ℕ) ∈ G') (hS : ∀ x ∈ S, ‖x‖ ≤ r) (hS' : ∀ x ∉ S, r ≤ ‖x‖)
    (hr : 0 < r) (hG : G.Finite) : ∀ᶠ ω in 𝓕, ∀ i y, (D ω).Marked S i y → ∀ g ∈ G, ∀ g' ∈ G,
      FreeGroup.lift (D ω).move g y = FreeGroup.lift (D ω).move g' y → g = g' := by
  refine Filter.mem_iff_ultrafilter.2 fun 𝓥 h𝓥 => ?_
  by_contra hcon
  have hU := h.mono h𝓥
  have hbad : ∀ᶠ ω in (𝓥 : Filter Ω), ∃ p : Fin m × 𝔼 × G × G, (D ω).Marked S p.1 p.2.1 ∧
      FreeGroup.lift (D ω).move p.2.2.1 p.2.1 = FreeGroup.lift (D ω).move p.2.2.2 p.2.1 ∧ p.2.2.1 ≠ p.2.2.2 := by
    filter_upwards [Ultrafilter.compl_mem_iff_notMem.2 hcon] with ω hω
    by_contra hB
    refine hω fun i y h1 g hg g' hg' h2 => ?_
    by_contra h3
    exact hB ⟨(i, y, ⟨g, hg⟩, ⟨g', hg'⟩), h1, h2, fun h4 => h3 (congrArg Subtype.val h4)⟩
  obtain ⟨p, hp⟩ := hbad.choice
  haveI := hG.to_subtype
  obtain ⟨i, hi⟩ := 𝓥.exists_const fun ω => (p ω).1
  obtain ⟨g, hg⟩ := 𝓥.exists_const fun ω => (p ω).2.2.1
  obtain ⟨g', hg'⟩ := 𝓥.exists_const fun ω => (p ω).2.2.2
  obtain ⟨Y, hY⟩ := exists_limit (r := r) 𝓥 (y := fun ω => (p ω).2.1) (hp.mono fun ω hω => hS _ hω.1.1)
  have hM : ∀ᶠ ω in (𝓥 : Filter Ω), (D ω).Marked S i (p ω).2.1 := by
    filter_upwards [hp, hi] with ω h1 h2
    exact h2 ▸ h1.1
  obtain ⟨h1, h2⟩ := hU.mark hS hS' hr hM hY
  have h3 : FreeGroup.lift V g Y = FreeGroup.lift V g' Y := by
    refine tendsto_nhds_unique (Settle.lift hU.letter g hY) ((Settle.lift hU.letter g' hY).congr' ?_)
    filter_upwards [hp, hg, hg'] with ω h4 h5 h6
    have h7 := h4.2.1
    rw [h5, h6] at h7
    exact h7.symm
  have hne : (g'.1)⁻¹ * g.1 ≠ 1 := by
    obtain ⟨ω, h4, h5, h6⟩ := (hp.and (hg.and hg')).exists
    intro h7
    refine h4.2.2 ?_
    rw [h5, h6]
    exact Subtype.ext (inv_mul_eq_one.1 h7).symm
  set u := (g'.1)⁻¹ * g.1 with hu
  have hfix : FreeGroup.lift V u Y = Y := by
    rw [hu, map_mul, map_inv]
    change (FreeGroup.lift V g'.1)⁻¹ (FreeGroup.lift V g.1 Y) = Y
    rw [h3]
    exact LinearIsometryEquiv.symm_apply_apply _ _
  have hpow : ∀ n : ℕ, FreeGroup.lift V (u ^ n) Y = Y := by
    intro n
    induction n with
    | zero => rw [pow_zero, map_one]; rfl
    | succ n ih =>
      rw [pow_succ, map_mul]
      change FreeGroup.lift V (u ^ n) (FreeGroup.lift V u Y) = Y
      rw [hfix, ih]
  refine h2 (hV (fun a => u ^ (a : ℕ)) (fun _ => i) ?_ (fun a => hG' g.1 g.2 g'.1 g'.2 a) Y fun a => ?_)
  · intro a b hab
    have h4 : ¬IsOfFinOrder u := not_isOfFinOrder_of_isMulTorsionFree hne
    exact Fin.ext (injective_pow_iff_not_isOfFinOrder.2 h4 (congrArg Prod.fst hab))
  · rw [hpow]
    exact h1

/-- Eventually at most two of the points in a finite part of an orbit carry marks. -/
theorem Settles.marks (h : Settles 𝓕 D V E F) (hV : InGeneralPosition V E G) (hS : ∀ x ∈ S, ‖x‖ ≤ r) (hS' : ∀ x ∉ S, r ≤ ‖x‖)
    (hr : 0 < r) (hG : G.Finite) : ∀ᶠ ω in 𝓕, ∀ i y, (D ω).Marked S i y → ∀ (w : Fin 3 → FreeGroup (Fin m × Bool)) (j : Fin 3 → Fin m),
      (∀ a, w a ∈ G ∧ (D ω).Marked S (j a) (FreeGroup.lift (D ω).move (w a) y)) → ¬Function.Injective fun a => (w a, j a) := by
  refine Filter.mem_iff_ultrafilter.2 fun 𝓥 h𝓥 => ?_
  by_contra hcon
  have hU := h.mono h𝓥
  have hbad : ∀ᶠ ω in (𝓥 : Filter Ω), ∃ p : Fin m × 𝔼 × (Fin 3 → G) × (Fin 3 → Fin m), (D ω).Marked S p.1 p.2.1 ∧
      (∀ a, (D ω).Marked S (p.2.2.2 a) (FreeGroup.lift (D ω).move (p.2.2.1 a) p.2.1)) ∧
      Function.Injective fun a => ((p.2.2.1 a : FreeGroup (Fin m × Bool)), p.2.2.2 a) := by
    filter_upwards [Ultrafilter.compl_mem_iff_notMem.2 hcon] with ω hω
    by_contra hB
    exact hω fun i y h1 w j h2 h3 => hB ⟨(i, y, fun a => ⟨w a, (h2 a).1⟩, j), h1, fun a => (h2 a).2, h3⟩
  obtain ⟨p, hp⟩ := hbad.choice
  haveI := hG.to_subtype
  obtain ⟨i, hi⟩ := 𝓥.exists_const fun ω => (p ω).1
  obtain ⟨w, hw⟩ := 𝓥.exists_const fun ω => (p ω).2.2.1
  obtain ⟨j, hj⟩ := 𝓥.exists_const fun ω => (p ω).2.2.2
  obtain ⟨Y, hY⟩ := exists_limit (r := r) 𝓥 (y := fun ω => (p ω).2.1) (hp.mono fun ω hω => hS _ hω.1.1)
  have hM : ∀ᶠ ω in (𝓥 : Filter Ω), (D ω).Marked S i (p ω).2.1 := by
    filter_upwards [hp, hi] with ω h1 h2
    exact h2 ▸ h1.1
  refine (hU.mark hS hS' hr hM hY).2 (hV (fun a => w a) j ?_ (fun a => (w a).2) Y fun a => ?_)
  · obtain ⟨ω, h4, h5, h6⟩ := (hp.and (hw.and hj)).exists
    have h7 := h4.2.2
    rw [h5, h6] at h7
    exact h7
  · refine (hU.mark hS hS' hr (y := fun ω => FreeGroup.lift (D ω).move (w a) (p ω).2.1) ?_ (Settle.lift hU.letter (w a).1 hY)).1
    filter_upwards [hp, hw, hj] with ω h4 h5 h6
    have h7 := h4.2.1 a
    rw [h5, h6] at h7
    exact h7

end Paper4
