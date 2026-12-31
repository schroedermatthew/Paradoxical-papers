import Paper4.CenterSystem
import Paper4.CentralChoice
import Paper4.MotionMatrix

/-!
# Paper 4: rational motions in dimension four (Lemma 10)

Every rotation of the space of dimension four has the form `x ↦ q x r*` with unit quaternions `q` and `r` (`exists_two4Hom`). So a
finite list of rotations and translations can be approximated by rational motions with the three properties of Lemma 10.
-/

namespace Paper4

open Quaternion Filter Topology
open scoped Classical RealInnerProductSpace

local notation "𝔽" => EuclideanSpace ℝ (Fin 4)

section Surjective

/-- Every unit quaternion is a square. -/
theorem exists_sqU (u : unitQ) : ∃ a : ℍ[ℝ], a ≠ 0 ∧ sqU a = u := by
  have hu := normSq_qval u
  rw [normSq_def'] at hu
  by_cases h : 1 + qval u = 0
  · -- `-1` is the square of `i`
    have h0 : (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) ≠ 0 := fun h1 => by simpa using congrArg QuaternionAlgebra.imI h1
    refine ⟨⟨0, 1, 0, 0⟩, h0, qval_injective ?_⟩
    have h1 := normSq_smul_sqU h0
    have h2 : normSq (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) = 1 := by rw [normSq_def']; norm_num
    rw [h2, one_smul] at h1
    rw [h1, eq_neg_of_add_eq_zero_right h]
    ext <;> simp
  · refine ⟨1 + qval u, h, qval_injective ?_⟩
    have h1 := normSq_smul_sqU h
    refine smul_right_injective _ (normSq_ne_zero.2 h) ?_
    change normSq (1 + qval u) • qval (sqU (1 + qval u)) = normSq (1 + qval u) • qval u
    rw [h1, normSq_def']
    generalize qval u = q at hu
    ext
    · simp
      linear_combination (-1 - q.re) * hu
    · simp
      linear_combination -q.imI * hu
    · simp
      linear_combination -q.imJ * hu
    · simp
      linear_combination -q.imK * hu

/-- The last three coordinates. -/
def im3 (x : 𝔽) : EuclideanSpace ℝ (Fin 3) := !₂[x 1, x 2, x 3]

/-- The vector with given last coordinates that is orthogonal to `1`. -/
def im4 (x : EuclideanSpace ℝ (Fin 3)) : 𝔽 := !₂[0, x 0, x 1, x 2]

theorem im3_im4 (x : EuclideanSpace ℝ (Fin 3)) : im3 (im4 x) = x := by
  ext i
  fin_cases i <;> simp [im3, im4]

theorem im3_add (x y : 𝔽) : im3 (x + y) = im3 x + im3 y := by
  ext i
  fin_cases i <;> simp [im3]

theorem im3_smul (c : ℝ) (x : 𝔽) : im3 (c • x) = c • im3 x := by
  ext i
  fin_cases i <;> simp [im3]

/-- **A rotation that fixes `1`** acts on the imaginary quaternions as a rotation of the space of dimension three. -/
theorem exists_rot3 {ρ : 𝔽 ≃ₗᵢ[ℝ] 𝔽} (h : detOf ρ = 1) (h1 : ρ (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1) :
    ∃ σ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3), detOf σ = 1 ∧ ∀ x, ρ x 0 = x 0 ∧ im3 (ρ x) = σ (im3 x) := by
  have h2 : ∀ x, ρ x 0 = x 0 := fun x => by
    have h3 := ρ.inner_map_map (EuclideanSpace.single 0 1) x
    rw [h1, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left] at h3
    simpa using h3
  have hn : ∀ x : 𝔽, ‖x‖ ^ 2 = x 0 ^ 2 + ‖im3 x‖ ^ 2 := fun x => by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_three]
    simp [im3]
    ring
  let σ₀ : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x => im3 (ρ (im4 x))
      map_add' := fun x y => by
        have h3 : im4 (x + y) = im4 x + im4 y := by
          ext i
          fin_cases i <;> simp [im4]
        rw [h3, map_add, im3_add]
      map_smul' := fun c x => by
        have h3 : im4 (c • x) = c • im4 x := by
          ext i
          fin_cases i <;> simp [im4]
        rw [h3, map_smul, im3_smul, RingHom.id_apply]
      norm_map' := fun x => by
        have h3 := hn (ρ (im4 x))
        rw [h2, ρ.norm_map, hn (im4 x), im3_im4] at h3
        exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (add_left_cancel h3)).symm }
  let σ := σ₀.toLinearIsometryEquiv rfl
  have h3 : ∀ x, im3 (ρ x) = σ (im3 x) := fun x => by
    have h4 : x = x 0 • EuclideanSpace.single 0 1 + im4 (im3 x) := by
      ext i
      fin_cases i <;> simp [im3, im4]
    have h5 : im3 (EuclideanSpace.single 0 1 : 𝔽) = 0 := by
      ext i
      fin_cases i <;> simp [im3]
    change im3 (ρ x) = im3 (ρ (im4 (im3 x)))
    conv_lhs => rw [h4, map_add, map_smul, h1, im3_add, im3_smul, h5, smul_zero, zero_add]
  refine ⟨σ, ?_, fun x => ⟨h2 x, h3 x⟩⟩
  -- expand the determinant along the first column
  rw [← det_matrixOf] at h ⊢
  have h4 : ∀ i, matrixOf ρ i 0 = if i = 0 then 1 else 0 := fun i => by
    change ρ (EuclideanSpace.single 0 1) i = _
    rw [h1]
    simp
  rw [Matrix.det_succ_column_zero] at h
  simp only [h4, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  rw [Fin.val_zero, pow_zero, one_mul] at h
  rw [← h]
  congr 1
  ext i j
  have h5 : im3 (EuclideanSpace.single j.succ 1 : 𝔽) = EuclideanSpace.single j 1 := by
    ext k
    fin_cases k <;> fin_cases j <;> simp [im3]
  change σ (EuclideanSpace.single j 1) i = ρ (EuclideanSpace.single j.succ 1) ((0 : Fin 4).succAbove i)
  rw [← h5, ← h3]
  fin_cases i <;> rfl

/-- **Every rotation in dimension four comes from two quaternions.** After a left multiplication it fixes `1`. Then it is a rotation of
the imaginary quaternions, and hence conjugation by a unit quaternion. -/
theorem exists_two4Hom {ρ : 𝔽 ≃ₗᵢ[ℝ] 𝔽} (h : detOf ρ = 1) : ∃ a b : ℍ[ℝ], a ≠ 0 ∧ b ≠ 0 ∧ ρ = two4Hom (sqU a, sqU b) := by
  -- the determinant of the rotations is one, because unit quaternions are squares
  have hdet : ∀ p : unitQ × unitQ, detOf (two4Hom p) = 1 := by
    intro p
    obtain ⟨a, ha, ha'⟩ := exists_sqU p.1
    obtain ⟨b, hb, hb'⟩ := exists_sqU p.2
    have h1 : p = (unitOf a ha, unitOf b hb) * (unitOf a ha, unitOf b hb) := by
      refine Prod.ext ?_ ?_
      · rw [← ha', sqU, dif_neg ha]; rfl
      · rw [← hb', sqU, dif_neg hb]; rfl
    rw [h1, _root_.map_mul, detOf_mul, detOf_mul_self]
  have he : emb4 (EuclideanSpace.single 0 1) = 1 := by ext <;> simp [emb4]
  have hn : ‖emb4 (ρ (EuclideanSpace.single 0 1))‖ = 1 := by
    rw [norm_emb4, ρ.norm_map]
    simp
  have h0 : emb4 (ρ (EuclideanSpace.single 0 1)) ≠ 0 := fun h1 => by
    rw [h1, norm_zero] at hn
    exact zero_ne_one hn
  -- the left multiplication
  set u := unitOf _ h0 with hu
  have hu' : qval u = emb4 (ρ (EuclideanSpace.single 0 1)) := by rw [hu, qval_unitOf, hn, inv_one, one_smul]
  have h1 : ∀ x, emb4 ((two4Hom (u⁻¹, 1) * ρ) x) = star (qval u) * emb4 (ρ x) := fun x => by
    have h2 : emb4 (two4Hom (u⁻¹, 1) (ρ x)) = qval u⁻¹ * emb4 (ρ x) * star (qval 1) := emb4_two4 _ _
    change emb4 (two4Hom (u⁻¹, 1) (ρ x)) = _
    rw [h2, qval_inv, qval_one, star_one, mul_one]
  obtain ⟨σ, hσ, h2⟩ := exists_rot3 (ρ := two4Hom (u⁻¹, 1) * ρ) (by rw [detOf_mul, hdet, h, one_mul])
    (emb4_injective (by rw [h1, ← hu', star_qval_mul, he]))
  -- a rotation of the imaginary quaternions
  obtain ⟨q, hq, rfl⟩ := exists_rotQ hσ
  have h3 : ∀ x, star (qval u) * emb4 (ρ x) * q = q * emb4 x := fun x => by
    have h4 : ∀ y : 𝔽, emb4 y = (y 0 : ℍ[ℝ]) + emb3 (im3 y) := fun y => by ext <;> simp [emb4, emb3, im3]
    rw [← h1, h4 ((two4Hom (u⁻¹, 1) * ρ) x), h4 x, (h2 x).1, (h2 x).2, add_mul, mul_add, emb3_rotQ hq, coe_commutes]
  set v := unitOf q hq with hv
  have hv' : qval v = ‖q‖⁻¹ • q := by rw [hv, qval_unitOf]
  have h4 : ∀ x, star (qval u) * emb4 (ρ x) * qval v = qval v * emb4 x := fun x => by
    rw [hv', mul_smul_comm, h3, smul_mul_assoc]
  obtain ⟨a, ha, ha'⟩ := exists_sqU (u * v)
  obtain ⟨b, hb, hb'⟩ := exists_sqU v
  refine ⟨a, b, ha, hb, LinearIsometryEquiv.ext fun x => emb4_injective ?_⟩
  have h5 : emb4 (two4Hom (u * v, v) x) = qval (u * v) * emb4 x * star (qval v) := emb4_two4 _ _
  rw [ha', hb', h5, qval_mul, mul_assoc (qval u), ← h4]
  calc emb4 (ρ x) = (qval u * star (qval u)) * emb4 (ρ x) * (qval v * star (qval v)) := by
        rw [qval_mul_star, qval_mul_star, one_mul, mul_one]
    _ = _ := by simp only [mul_assoc]

end Surjective

section Statement

variable {C B : Type*} [Fintype C] [Fintype B]

/-- The rotation given by two quaternions depends continuously on them. -/
theorem tendsto_two4Hom_sqU {α β : ℍ[ℝ]} (hα : α ≠ 0) (hβ : β ≠ 0) (x : 𝔽) :
    Tendsto (fun p : ℍ[ℝ] × ℍ[ℝ] => two4Hom (sqU p.1, sqU p.2) x) (𝓝 (α, β)) (𝓝 (two4Hom (sqU α, sqU β) x)) := by
  have hq : ∀ {α : ℍ[ℝ]}, α ≠ 0 → Tendsto (fun a : ℍ[ℝ] => qval (sqU a)) (𝓝 α) (𝓝 (qval (sqU α))) := by
    intro α hα
    have h1 : ∀ a : ℍ[ℝ], a ≠ 0 → qval (sqU a) = (‖a‖ * ‖a‖)⁻¹ • (a * a) := fun a ha => by
      rw [← normSq_smul_sqU ha, normSq_eq_norm_mul_self, inv_smul_smul₀ (mul_ne_zero (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 ha))]
    rw [h1 α hα]
    have h2 : Tendsto (fun a : ℍ[ℝ] => (‖a‖ * ‖a‖)⁻¹ • (a * a)) (𝓝 α) (𝓝 ((‖α‖ * ‖α‖)⁻¹ • (α * α))) :=
      ((tendsto_id.norm.mul tendsto_id.norm).inv₀ (mul_ne_zero (norm_ne_zero_iff.2 hα) (norm_ne_zero_iff.2 hα))).smul
        (tendsto_id.mul tendsto_id)
    refine h2.congr' ?_
    filter_upwards [isOpen_ne.mem_nhds hα] with a ha
    exact (h1 a ha).symm
  have h3 : Tendsto (fun p : ℍ[ℝ] × ℍ[ℝ] => qval (sqU p.1) * emb4 x * star (qval (sqU p.2))) (𝓝 (α, β))
      (𝓝 (qval (sqU α) * emb4 x * star (qval (sqU β)))) :=
    (((hq hα).comp (continuous_fst.tendsto (α, β))).mul_const _).mul (((hq hβ).comp (continuous_snd.tendsto (α, β))).star)
  rw [tendsto_iff_norm_sub_tendsto_zero] at h3 ⊢
  refine h3.congr fun p => ?_
  have h4 : ∀ q : unitQ × unitQ, emb4 (two4Hom q x) = qval q.1 * emb4 x * star (qval q.2) := fun q => emb4_two4 _ _
  rw [← norm_emb4, emb4_sub, h4, h4]

/-- **Lemma 10 (rational motions).** A finite list of motions of the space of dimension four is given by rotations `ρ l` and, for the
letters in `B`, by translations `τ b`. The letters in `C` are central. There are rational motions as close to them as we like with the
following properties. No nontrivial word in the central letters fixes a nonzero vector. For every `t ≠ 0` the motions `g` with the
translations `t • σ b` have the other two properties: the images of zero under reduced words of length less than `L / 2` that contain
letters of `B` are not zero and determine the first letter, and there are at most `(1 + 1 / L) |Y|` edges in a finite set `Y`. -/
theorem lemma10 (ρ : C ⊕ B → 𝔽 ≃ₗᵢ[ℝ] 𝔽) (hρ : ∀ l, detOf (ρ l) = 1) (τ : B → 𝔽) {ε : ℝ} (hε : 0 < ε) {L : ℕ} (hL : 1 ≤ L) :
    ∃ (R : C ⊕ B → 𝔽 ≃ₗᵢ[ℝ] 𝔽) (σ : B → 𝔽),
      (∀ l i, ‖R l (EuclideanSpace.single i 1) - ρ l (EuclideanSpace.single i 1)‖ < ε) ∧ (∀ b, ‖σ b - τ b‖ < ε) ∧
      (∀ l, detOf (R l) = 1 ∧ ∀ x ∈ ratPoints (Fin 4), R l x ∈ ratPoints (Fin 4)) ∧ (∀ b, σ b ∈ ratPoints (Fin 4)) ∧
      (∀ h : FreeGroup C, h ≠ 1 → ∀ x : 𝔽, x ≠ 0 → FreeGroup.lift (fun c => R (.inl c)) h x ≠ x) ∧
      ∀ (g : C ⊕ B → 𝔽 ≃ᵢ 𝔽) (t : ℝ), t ≠ 0 → (∀ c x, g (.inl c) x = R (.inl c) x) → (∀ b x, g (.inr b) x = R (.inr b) x + t • σ b) →
        (∀ W W' : List ((C ⊕ B) × Bool), FreeGroup.IsReduced W → FreeGroup.IsReduced W' → 2 * W.length < L → 2 * W'.length < L →
          (∃ x ∈ W, x.1.isRight = true) → (∃ x ∈ W', x.1.isRight = true) → FreeGroup.lift g (FreeGroup.mk W) 0 ≠ 0 ∧
            (FreeGroup.lift g (FreeGroup.mk W) 0 = FreeGroup.lift g (FreeGroup.mk W') 0 → W.head? = W'.head?)) ∧
        ∀ (Y : Finset 𝔽) (K : Finset (𝔽 × (C ⊕ B))), (∀ e ∈ K, e.1 ∈ Y ∧ g e.2 e.1 ∈ Y) → (∀ c, (0, Sum.inl c) ∉ K) →
          L * K.card ≤ (L + 1) * Y.card := by
  choose α β hα hβ hαβ using fun l => exists_two4Hom (hρ l)
  -- quaternions close to the given ones give rotations close to the given ones
  have h1 : ∀ᶠ p : (C ⊕ B → ℍ[ℝ]) × (C ⊕ B → ℍ[ℝ]) in 𝓝 (α, β), ∀ l i,
      ‖two4Hom (sqU (p.1 l), sqU (p.2 l)) (EuclideanSpace.single i 1) - ρ l (EuclideanSpace.single i 1)‖ < ε := by
    refine eventually_all.2 fun l => eventually_all.2 fun i => ?_
    have h2 := tendsto_two4Hom_sqU (hα l) (hβ l) (EuclideanSpace.single i (1 : ℝ))
    rw [← hαβ l] at h2
    have h3 : Tendsto (fun p : (C ⊕ B → ℍ[ℝ]) × (C ⊕ B → ℍ[ℝ]) => (p.1 l, p.2 l)) (𝓝 (α, β)) (𝓝 (α l, β l)) :=
      (((continuous_apply l).comp continuous_fst).prodMk ((continuous_apply l).comp continuous_snd)).tendsto (α, β)
    have h4 := (h2.comp h3).sub_const (ρ l (EuclideanSpace.single i (1 : ℝ)))
    rw [sub_self] at h4
    have h5 := h4.norm
    rw [norm_zero] at h5
    exact h5.eventually_lt_const hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.eventually_nhds_iff.1 h1
  have hm : 0 < min ε δ := lt_min hε hδ
  obtain ⟨ac, bc, hac, hbc, hre⟩ := exists_central (fun c : C => α (.inl c)) (fun c => β (.inl c)) hm
  obtain ⟨ab, bb, σ, hab, hbb, hσ, O, i₀, hi, N, N', r, w, hk, H⟩ := exists_letters (q := fun c => sqU (ac c)) (r := fun c => sqU (bc c))
    (fun c => (hac c).2.1.sqU (hac c).1) (fun c => (hbc c).2.1.sqU (hbc c).1) hre (fun b : B => α (.inr b)) (fun b => β (.inr b))
    τ hm hL
  let a : C ⊕ B → ℍ[ℝ] := Sum.elim ac ab
  let b : C ⊕ B → ℍ[ℝ] := Sum.elim bc bb
  have ha : ∀ l, a l ≠ 0 ∧ IsRatQ (a l) ∧ ‖a l - α l‖ < min ε δ := by
    rintro (c | b)
    exacts [hac c, hab b]
  have hb : ∀ l, b l ≠ 0 ∧ IsRatQ (b l) ∧ ‖b l - β l‖ < min ε δ := by
    rintro (c | b)
    exacts [hbc c, hbb b]
  have hfix : ∀ h : FreeGroup C, h ≠ 1 → ∀ x : 𝔽, x ≠ 0 →
      two4Hom (FreeGroup.lift (fun c => sqU (ac c)) h, FreeGroup.lift (fun c => sqU (bc c)) h) x ≠ x := fun h hh x hx =>
    not_fixed_of_re (fun h hh => (hre h hh).1) h hh x hx
  refine ⟨fun l => two4Hom (sqU (a l), sqU (b l)), σ, ?_, fun s => (hσ s).2.trans_le (min_le_left _ _), fun l => ⟨?_, fun x hx => ?_⟩,
    fun s => (hσ s).1, fun h hh x hx => ?_, fun g t ht hgC hgB => ?_⟩
  · refine hclose (y := (a, b)) ?_
    rw [Prod.dist_eq]
    refine max_lt ((dist_pi_lt_iff hδ).2 fun l => ?_) ((dist_pi_lt_iff hδ).2 fun l => ?_)
    · rw [dist_eq_norm]
      exact (ha l).2.2.trans_le (min_le_right _ _)
    · rw [dist_eq_norm]
      exact (hb l).2.2.trans_le (min_le_right _ _)
  · change detOf (two4Hom (sqU (a l), sqU (b l))) = 1
    have h2 : (sqU (a l), sqU (b l)) = (unitOf (a l) (ha l).1, unitOf (b l) (hb l).1) * (unitOf (a l) (ha l).1, unitOf (b l) (hb l).1) := by
      rw [sqU, dif_neg (ha l).1, sqU, dif_neg (hb l).1]
      rfl
    rw [h2, _root_.map_mul, detOf_mul, detOf_mul_self]
  · exact two4Hom_mem_ratPoints ((ha l).2.1.sqU (ha l).1) ((hb l).2.1.sqU (hb l).1) hx
  · have h2 : FreeGroup.lift (fun c => two4Hom (sqU (a (.inl c)), sqU (b (.inl c)))) =
        two4Hom.comp ((FreeGroup.lift fun c => sqU (ac c)).prod (FreeGroup.lift fun c => sqU (bc c))) :=
      FreeGroup.ext_hom _ _ fun c => by simp [a, b]
    rw [h2]
    exact hfix h hh x hx
  · have hspread : ∀ n : ℕ, n + n < L → Spread g (fun l => l.isRight = true) L n := fun n hn => by
      refine H.spread hk hfix (Equiv.refl _) (g := g) ht (fun z x => ?_) le_rfl hn
      rcases z with c | s
      · change g (.inl c) (t • x) = t • two4Hom (sqU (ac c), sqU (bc c)) x
        rw [hgC, _root_.map_smul]
        rfl
      · change g (.inr s) (t • x) = t • (two4Hom (sqU (ab s), sqU (bb s)) x + σ s)
        rw [hgB, _root_.map_smul, smul_add]
        rfl
    refine ⟨fun W W' hW hW' hl hl' hB hB' => ?_, fun Y K hK h0 => (hspread 0 (by omega)).edges Y K fun e he => ⟨fun h2 h3 => ?_, hK e he⟩⟩
    · have h2 := hspread (max W.length W'.length) (by omega)
      exact ⟨h2.center W hW (le_max_left _ _) hB, h2.first W W' hW hW' (le_max_left _ _) (le_max_right _ _) hB hB'⟩
    · obtain ⟨x, c | s⟩ := e
      · dsimp only at h3
        exact h0 c (h3 ▸ he)
      · exact h2 rfl

end Statement

end Paper4
