import Paper4.RowChoices
import Paper4.Lemma13
import Paper4.Construction4m

/-!
# Paper 4: three pieces for each copy in dimension three (Theorem 1 for `n = 3`, Section 11)

The data are chosen in three steps. Near the reference data Lemma 14 holds. Close to the reference data there are data in general
position, and near these few marks are close to each other in the orbits. Close to such data Lemma 13 gives rational data with few
edges. All conditions hold together, and Lemma 9 gives the solutions.
-/

namespace Paper4

open Filter Topology Metric Quaternion
open scoped RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

section Tiny

/-- The pairs `(δ, t)` with `0 < t < δ ^ 2` and `δ → 0` from above. -/
def tiny : Filter (ℝ × ℝ) := comap Prod.fst (𝓝[>] 0) ⊓ 𝓟 {p | 0 < p.2 ∧ p.2 < p.1 ^ 2}

theorem exists_of_tiny {P : ℝ × ℝ → Prop} (h : ∀ᶠ p in tiny, P p) : ∃ δ > 0, ∀ t, 0 < t → t < δ ^ 2 → P (δ, t) := by
  rw [tiny, eventually_inf_principal, eventually_comap] at h
  obtain ⟨δ, h1, h2⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨δ, h2, fun t h3 h4 => h1 (δ, t) rfl ⟨h3, h4⟩⟩

theorem tendsto_tiny : Tendsto Prod.fst tiny (𝓝[>] (0 : ℝ)) := tendsto_comap.mono_left inf_le_left

theorem tiny_lt : ∀ᶠ p in tiny, 0 < p.2 ∧ p.2 < p.1 ^ 2 := mem_inf_of_right (mem_principal_self _)

end Tiny

variable {m : ℕ}

/-- The rotations, given by quaternions, and the vectors `e` and `d`. -/
abbrev Shape (m : ℕ) := (Fin m × Bool → ℍ[ℝ]) × (Fin m → 𝔼) × (Fin m → 𝔼)

/-- The data with a given shape and given `δ` and `t`. -/
noncomputable def shapeData (p : Shape m × ℝ × ℝ) : RowData m where
  U i b := rotQ (p.1.1 (i, b))
  e := p.1.2.1
  d := p.1.2.2
  δ := p.2.1
  t := p.2.2

theorem settles_shapeData (P : Shape m) (h : ∀ a, P.1 a ≠ 0) (hE : ∀ i, ‖P.2.1 i‖ < 2) (hF : ∀ i, ‖P.2.2 i‖ < 4) :
    Settles (𝓝 P ×ˢ tiny) shapeData (fun a => rotQ (P.1 a)) P.2.1 P.2.2 where
  U a x := tendsto_rotQ (h a) ((((continuous_apply a).comp continuous_fst).tendsto P).comp tendsto_fst) x
  e i := (((continuous_apply i).comp (continuous_fst.comp continuous_snd)).tendsto P).comp tendsto_fst
  d i := (((continuous_apply i).comp (continuous_snd.comp continuous_snd)).tendsto P).comp tendsto_fst
  normE := hE
  normF := hF
  δ := (tendsto_tiny.mono_right nhdsWithin_le_nhds).comp tendsto_snd
  pos := tendsto_snd.eventually (tendsto_tiny.eventually self_mem_nhdsWithin)
  t := tendsto_snd.eventually tiny_lt

theorem ball_cases {n : ℕ} {r : ℝ} {S : Set (EuclideanSpace ℝ (Fin n))} (hS : S = ball 0 r ∨ S = closedBall 0 r) :
    (∀ x ∈ S, ‖x‖ ≤ r) ∧ ∀ x ∉ S, r ≤ ‖x‖ := by
  rcases hS with rfl | rfl
  · exact ⟨fun x hx => (mem_ball_zero_iff.1 hx).le, fun x hx => not_lt.1 fun h => hx (mem_ball_zero_iff.2 h)⟩
  · exact ⟨fun x hx => mem_closedBall_zero_iff.1 hx, fun x hx => (not_le.1 fun h => hx (mem_closedBall_zero_iff.2 h)).le⟩

theorem eventually_balls {n : ℕ} {Ω : Type*} {𝓤 : Filter Ω} {r : ℝ} {P : Set (EuclideanSpace ℝ (Fin n)) → Ω → Prop}
    (h : ∀ S, S = ball 0 r ∨ S = closedBall 0 r → ∀ᶠ ω in 𝓤, P S ω) :
    ∀ᶠ ω in 𝓤, ∀ S, S = ball 0 r ∨ S = closedBall 0 r → P S ω := by
  filter_upwards [h _ (Or.inl rfl), h _ (Or.inr rfl)] with ω h1 h2 S hS
  rcases hS with rfl | rfl
  exacts [h1, h2]

/-- **Type C rows (§10.1).** The unscaled directions converge to `± refE`, whose last coordinate is nonzero. -/
theorem Approach.move_zero_ne {Ω : Type*} {𝓤 : Filter Ω} {D : Ω → RowData m} {γ φ : Fin m → ℝ}
    (h : Approach 𝓤 D γ φ) : ∀ᶠ ω in 𝓤, ∀ a, (D ω).move a 0 ≠ 0 := by
  refine eventually_all.2 ?_
  rintro ⟨i, b⟩
  have h1 : Tendsto (fun ω => (D ω).vec i b) 𝓤 (𝓝 ((cond b 1 (-1) : ℝ) • refE (φ i) + (0 : ℝ) • refD (φ i))) :=
    ((h.e i).const_smul _).add (h.δ.smul (h.d i))
  rw [zero_smul, add_zero] at h1
  have h2 : refE (φ i) ≠ 0 := by
    intro he
    have h3 := congrArg (fun x : 𝔼 => x 2) he
    simp [refE] at h3
  have h3 := h1.eventually_ne (smul_ne_zero (by cases b <;> simp : (cond b 1 (-1) : ℝ) ≠ 0) h2)
  filter_upwards [h3, (h.small i).scale] with ω hv ht
  rw [RowData.move_apply, RowData.act, map_zero, zero_add]
  exact smul_ne_zero ht.1.ne' hv

/-- **The data.** There are rational rotations and nonzero rational translations that satisfy all conditions. -/
theorem exists_goodData (m : ℕ) {r : ℝ} (hr : 0 < r) (M : ℕ) {G : Set (FreeGroup (Fin m × Bool))} (hG : G.Finite) :
    ∃ (q : Fin m × Bool → ℍ[ℝ]) (σ : Fin m × Bool → 𝔼) (t : ℚ) (D : RowData m),
      (∀ a, q a ≠ 0 ∧ IsRatQ (q a) ∧ σ a ∈ ratPoints (Fin 3)) ∧ (∀ a x, D.move a x = rotQ (q a) x + (t : ℝ) • σ a) ∧
      (∀ (Y : Finset 𝔼) (K : Finset (𝔼 × (Fin m × Bool))), (∀ e ∈ K, e.1 ∈ Y ∧ D.move e.2 e.1 ∈ Y) →
        M * K.card ≤ (M + 1) * Y.card) ∧
      (∀ S, S = ball 0 r ∨ S = closedBall 0 r → D.Good S (walkBound m + 1) G) ∧
      0 < D.δ ∧ D.δ < 1 ∧ 0 < D.t ∧ D.t < D.δ ^ 2 ∧ (∀ a, D.move a 0 ≠ 0) := by
  obtain ⟨γ, φ, ha⟩ := exists_angles m (walkBound m + 1)
  -- the reference data
  let P₀ : Shape m := (fun a => axisQ (cond a.2 2 1 * γ a.1), fun i => refE (φ i), fun i => refD (φ i))
  have h1 : Approach (𝓝 P₀ ×ˢ tiny) shapeData γ φ :=
    (settles_shapeData P₀ (fun a => axisQ_ne_zero _) (fun i => norm_refE_lt _) fun i => norm_refD_lt _).approach
  have h2 := eventually_balls (r := r) fun S hS => lemma14 rfl ha (ball_cases hS).1 (ball_cases hS).2 hr h1
  obtain ⟨pa, hpa, pb, hpb, hP⟩ := eventually_prod_iff.1 (h2.and (h1.move_zero_ne.and (h1.δ.eventually_lt_const one_pos)))
  -- data in general position close to the reference data
  have h3 : ∀ᶠ P in 𝓝 P₀, ∀ᶠ P' in 𝓝 P, pa P' := eventually_eventually_nhds.2 hpa
  have h4 : ∀ᶠ P : Shape m in 𝓝 P₀, ∀ i, ‖P.2.1 i‖ < 2 := eventually_all.2 fun i =>
    ((continuous_norm.comp ((continuous_apply i).comp (continuous_fst.comp continuous_snd))).tendsto P₀).eventually_lt_const
      (norm_refE_lt _)
  obtain ⟨ε, hε, hclose⟩ := Metric.eventually_nhds_iff.1 (h3.and h4)
  -- the words of `G` and the words that would fix a mark
  let G' : Set (FreeGroup (Fin m × Bool)) := G ∪ ⋃ g ∈ G, ⋃ g' ∈ G, Set.range fun k : Fin 3 => (g'⁻¹ * g) ^ (k : ℕ)
  have hG' : G'.Finite := hG.union (hG.biUnion fun g _ => hG.biUnion fun g' _ => Set.finite_range _)
  have hpow : ∀ g ∈ G, ∀ g' ∈ G, ∀ k : Fin 3, (g'⁻¹ * g) ^ (k : ℕ) ∈ G' := fun g hg g' hg' k =>
    Or.inr (Set.mem_biUnion hg (Set.mem_biUnion hg' ⟨k, rfl⟩))
  obtain ⟨q₁, e₁, hq₁, he₁, hgen⟩ := general_position P₀.1 (fun a => axisQ_ne_zero _) P₀.2.1 hε hG'
  let P₁ : Shape m := (q₁, e₁, P₀.2.2)
  have h5 : dist P₁ P₀ < ε := by
    rw [Prod.dist_eq, Prod.dist_eq]
    refine max_lt ((dist_pi_lt_iff hε).2 fun a => ?_) (max_lt ((dist_pi_lt_iff hε).2 fun i => ?_) ?_)
    · rw [dist_eq_norm]
      exact (hq₁ a).2
    · rw [dist_eq_norm]
      exact he₁ i
    · rw [dist_self]
      exact hε
  obtain ⟨h6, h7⟩ := hclose h5
  have h8 := settles_shapeData P₁ (fun a => (hq₁ a).1) h7 fun i => norm_refD_lt _
  have h9 : ∀ᶠ ω in 𝓝 P₁ ×ˢ tiny, ∀ S, S = ball 0 r ∨ S = closedBall 0 r →
      (shapeData ω).Good S (walkBound m + 1) G ∧ (∀ a, (shapeData ω).move a 0 ≠ 0) ∧ (shapeData ω).δ < 1 := by
    refine eventually_balls fun S hS => ?_
    filter_upwards [h8.words hgen hpow (ball_cases hS).1 (ball_cases hS).2 hr hG,
      h8.marks (fun w i hw hwG => hgen w i hw fun a => Or.inl (hwG a)) (ball_cases hS).1 (ball_cases hS).2 hr hG,
      tendsto_fst.eventually h6, tendsto_snd.eventually hpb]
      with ω h11 h12 h13 h14
    obtain ⟨h15, h16⟩ := hP h13 h14
    exact ⟨⟨(h15 S hS).1, (h15 S hS).2, h11, h12⟩, h16⟩
  obtain ⟨pa', hpa', pb', hpb', hP'⟩ := eventually_prod_iff.1 h9
  obtain ⟨δ, hδ, hδt⟩ := exists_of_tiny hpb'
  -- rational data close to these data
  let lam : Fin m → ℝ := fun i => δ ^ (3 * (i : ℕ))
  have hlam : ∀ i, 0 < lam i := fun i => pow_pos hδ _
  let τ : Fin m × Bool → 𝔼 := fun a => lam a.1 • ((cond a.2 1 (-1) : ℝ) • e₁ a.1 + δ • refD (φ a.1))
  let back : (Fin m × Bool → ℍ[ℝ]) × (Fin m × Bool → 𝔼) → Shape m := fun p =>
    (p.1, fun i => (2 * lam i)⁻¹ • (p.2 (i, true) - p.2 (i, false)), fun i => (2 * lam i * δ)⁻¹ • (p.2 (i, true) + p.2 (i, false)))
  have hback : Continuous back := by fun_prop
  have hback₁ : back (q₁, τ) = P₁ := by
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · change (2 * lam i)⁻¹ • (lam i • ((1 : ℝ) • e₁ i + δ • refD (φ i)) - lam i • ((-1 : ℝ) • e₁ i + δ • refD (φ i))) = e₁ i
      rw [inv_smul_eq_iff₀ (mul_pos two_pos (hlam i)).ne']
      module
    · change (2 * lam i * δ)⁻¹ • (lam i • ((1 : ℝ) • e₁ i + δ • refD (φ i)) + lam i • ((-1 : ℝ) • e₁ i + δ • refD (φ i))) =
        refD (φ i)
      rw [inv_smul_eq_iff₀ (mul_pos (mul_pos two_pos (hlam i)) hδ).ne']
      module
  have h10 : ∀ᶠ p in 𝓝 (q₁, τ), pa' (back p) := (hback.tendsto' _ _ hback₁).eventually hpa'
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 h10
  obtain ⟨q, σ, h11, h12, h13⟩ := lemma13_quaternions q₁ τ hη M
  have h14 : pa' (back (q, σ)) := by
    refine hη' ?_
    rw [Prod.dist_eq]
    refine max_lt ((dist_pi_lt_iff hη).2 fun a => ?_) ((dist_pi_lt_iff hη).2 fun a => ?_)
    · rw [dist_eq_norm]
      exact (h12 a).1
    · rw [dist_eq_norm]
      exact (h12 a).2
  obtain ⟨t, ht0, ht1⟩ := exists_rat_btwn (pow_pos hδ 2)
  have hmove : ∀ a x, (shapeData (back (q, σ), δ, (t : ℝ))).move a x = rotQ (q a) x + (t : ℝ) • σ a := by
    rintro ⟨i, b⟩ x
    change rotQ (q (i, b)) x + ((t : ℝ) * lam i) • ((cond b 1 (-1) : ℝ) • ((2 * lam i)⁻¹ • (σ (i, true) - σ (i, false))) +
      δ • ((2 * lam i * δ)⁻¹ • (σ (i, true) + σ (i, false)))) = _
    rw [mul_smul]
    congr 2
    have h15 : lam i * (2 * lam i)⁻¹ = 1 / 2 := by
      have := (hlam i).ne'
      field_simp
    have h16 : lam i * (δ * (2 * lam i * δ)⁻¹) = 1 / 2 := by
      have := (hlam i).ne'
      field_simp
    rw [smul_add, smul_comm (lam i), smul_smul (lam i), smul_smul δ, smul_smul (lam i), h15, h16]
    cases b
    · change (-1 : ℝ) • (1 / 2 : ℝ) • (σ (i, true) - σ (i, false)) + (1 / 2 : ℝ) • (σ (i, true) + σ (i, false)) = σ (i, false)
      module
    · change (1 : ℝ) • (1 / 2 : ℝ) • (σ (i, true) - σ (i, false)) + (1 / 2 : ℝ) • (σ (i, true) + σ (i, false)) = σ (i, true)
      module
  refine ⟨q, σ, t, shapeData (back (q, σ), δ, (t : ℝ)), h11, hmove, fun Y K hK => h13 t ht0.ne' Y K fun e he => ?_, ?_⟩
  · rw [← hmove]
    exact hK e he
  · have hgood := hP' h14 (hδt t ht0 ht1)
    obtain ⟨hmoves, hlt⟩ := (hgood _ (Or.inl rfl)).2
    exact ⟨fun S hS => (hgood S hS).1, hδ, hlt, ht0, ht1, hmoves⟩

/-- **The solutions with three pieces for each copy.** -/
theorem doubleSolution_three (hm : 2 ≤ m) {r : ℝ} (hr : 0 < r) (hsph : ∀ x ∈ ratPoints (Fin 3), ‖x‖ ≠ r) :
    DoubleSolution 3 m (3 * m) r := by
  set N := 24 * (Fintype.card (RowLabel m) ^ 2 + 1) ^ (walkBound m + 1) with hN
  obtain ⟨q, σ, t, D, h1, h2, h3, h4, -⟩ := exists_goodData m hr (4 * N + 1)
    ((finite_wordBall (row := (Prod.fst : RowLabel m → Fin m)) (idl := idLabel) (4 * N)).image toLetters)
  have hmem : ∀ a, D.move a ∈ ratMotions 3 := fun a => by
    refine mem_ratMotions_of_eq (h2 a) (detOf_rotQ _) (fun x hx => rotQ_mem_ratPoints (h1 a).1 (h1 a).2.1 hx) (fun x hx => ?_)
      (ratPoints_smul t (h1 a).2.2)
    exact ((rotQ_mem_ratRotations (h1 a).1 (h1 a).2.1).2 _).1 (by rwa [LinearIsometryEquiv.apply_symm_apply])
  let s : RowLabel m → ratMotions 3 := fun i => i.2.elim 1 fun b => ⟨D.move (i.1, b), hmem _⟩
  have hc1 : Carries D (id : 𝔼 → 𝔼) s := ⟨Function.injective_id, fun _ => rfl, fun _ _ _ => rfl⟩
  have hc2 : Carries D (Subtype.val : ratPoints (Fin 3) → 𝔼) s := ⟨Subtype.val_injective, fun _ => rfl, fun _ _ _ => rfl⟩
  have hG : ∀ g ∈ wordBall (Prod.fst : RowLabel m → Fin m) idLabel (4 * N), toLetters g ∈
      toLetters '' wordBall (Prod.fst : RowLabel m → Fin m) idLabel (4 * N) := fun g hg => Set.mem_image_of_mem _ hg
  refine ⟨RowLabel m, inferInstance, Prod.fst, s, ?_, ?_, fun U hU => ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
    exact mul_comm _ _
  · have h5 := (h4 _ (Or.inl rfl)).criterion hc2 hm (Nat.le_add_left 1 _) le_rfl hG h3
    have h6 : {x : ratPoints (Fin 3) | ‖(x : 𝔼)‖ < r} = Subtype.val ⁻¹' ball (0 : 𝔼) r := by
      ext x
      simp
    have h7 : IsClopen (Subtype.val ⁻¹' ball (0 : 𝔼) r : Set (ratPoints (Fin 3))) := by
      refine ⟨?_, isOpen_ball.preimage continuous_subtype_val⟩
      have h8 : (Subtype.val ⁻¹' ball (0 : 𝔼) r : Set (ratPoints (Fin 3))) = Subtype.val ⁻¹' closedBall (0 : 𝔼) r := by
        ext x
        simp only [Set.mem_preimage, mem_ball_zero_iff, mem_closedBall_zero_iff]
        exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (hsph x x.2)⟩
      rw [h8]
      exact isClosed_closedBall.preimage continuous_subtype_val
    obtain ⟨P, hP, hPc⟩ := lemma9_clopen h5 h7 fun _ => h7
    rw [h6]
    exact ⟨P, hP.isSolution, hPc⟩
  · obtain ⟨P, hP⟩ := lemma9 ((h4 U hU).criterion hc1 hm (Nat.le_add_left 1 _) le_rfl hG h3)
    exact ⟨P, hP.isSolution⟩

/-- **Theorem 1 for `n = 3`.** -/
theorem optimalCounts_three (hm : 2 ≤ m) : OptimalCounts 3 m :=
  optimalCounts_of_doubleSolution le_rfl hm fun r hr hsph => by
    rw [pieceNumber, if_pos rfl]
    exact doubleSolution_three hm hr hsph

end Paper4
