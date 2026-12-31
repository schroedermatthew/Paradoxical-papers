import Paper4.CenterRows

/-!
# Paper 4: the same list of motions for the rational ball and for the real ball (Sections 5 and 6)
-/

namespace Paper4

open MulAction FreeGroup Topology Metric
open scoped RealInnerProductSpace

namespace RotationData

/-- The rotations are rational and preserve the orientation, and the two points on the axis are rational. -/
structure Rational {ι : Type*} [Fintype ι] (S : RotationData (EuclideanSpace ℝ ι)) : Prop where
  rot_mem : ∀ g, ∀ x ∈ ratPoints ι, S.rot g x ∈ ratPoints ι
  e₁_mem : S.e₁ ∈ ratPoints ι
  e₂_mem : S.e₂ ∈ ratPoints ι
  det : ∀ g, detOf (S.rot g) = 1

namespace Rational

section General

variable {ι : Type*} [Fintype ι] {S : RotationData (EuclideanSpace ℝ ι)} (hQ : S.Rational)

include hQ

theorem rot_symm_mem (g : FreeGroup Bool) {x : EuclideanSpace ℝ ι} (hx : x ∈ ratPoints ι) :
    (S.rot g).symm x ∈ ratPoints ι := by
  have h1 := hQ.rot_mem g⁻¹ x hx
  rwa [_root_.map_inv] at h1

theorem v_mem : S.v ∈ ratPoints ι := ratPoints_sub hQ.e₂_mem (hQ.rot_mem _ _ hQ.e₁_mem)

theorem z₀_mem : S.z₀ ∈ ratPoints ι := ratPoints_neg (hQ.rot_symm_mem _ hQ.v_mem)

end General

variable {n : ℕ} {S : RotationData (EuclideanSpace ℝ (Fin n))} (hQ : S.Rational)

/-- A rotation of the group as a rational motion. -/
noncomputable def rotMotion (g : FreeGroup Bool) : ratMotions n :=
  ⟨(S.rot g).toIsometryEquiv, mem_ratMotions_of_eq (ρ := S.rot g) (v := 0) (fun _ => (add_zero _).symm) (hQ.det g)
    (hQ.rot_mem g) (fun _ hx => hQ.rot_symm_mem g hx) ratPoints_zero⟩

/-- The motion `t` as a rational motion. -/
noncomputable def tMotion (l : ℚ) : ratMotions n :=
  ⟨S.motion l, mem_ratMotions_of_eq (ρ := S.τ) (v := (l : ℝ) • S.v) (fun _ => rfl) (hQ.det _) (hQ.rot_mem _)
    (fun _ hx => hQ.rot_symm_mem _ hx) (ratPoints_smul l hQ.v_mem)⟩

/-- The translation by a rational vector. -/
noncomputable def shift {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ ratPoints (Fin n)) : ratMotions n :=
  ⟨IsometryEquiv.addRight v, mem_ratMotions_of_eq (ρ := 1) (v := v) (fun _ => rfl) detOf_one (fun _ hx => hx)
    (fun _ hx => hx) hv⟩

variable {J : Type*}

/-- **The list of motions.** -/
noncomputable def motions {j₀ : J} (w : Rot J →* FreeGroup Bool) (l : ℚ) (μ : {j : J // j ≠ j₀} → ℚ) : Label J j₀ → ratMotions n
  | Sum.inl (Sum.inl a) => ![1, hQ.rotMotion (of true), hQ.tMotion l] a
  | Sum.inl (Sum.inr p) => hQ.rotMotion (w (Paper4.rot p.1 p.2))
  | Sum.inr j => shift (ratPoints_neg (ratPoints_smul (μ j) hQ.z₀_mem))

theorem shift_inv_smul {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ ratPoints (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    (shift hv)⁻¹ • x = x - v := by
  rw [inv_smul_eq_iff]
  change x = x - v + v
  abel

end Rational

variable {n : ℕ} {S : RotationData (EuclideanSpace ℝ (Fin n))}

/-- **The construction for the rational ball and for the real ball, with one list of motions.** The rational ball has
no rational points on its boundary. The real ball can be open or closed. -/
theorem Good.exists_solutions (hS : S.Good) (hQ : S.Rational) {r : ℝ} (hr : 0 < r)
    (hsph : ∀ x ∈ ratPoints (Fin n), ‖x‖ ≠ r) {J : Type*} [Finite J] [DecidableEq J] (j₀ : J) :
    ∃ s : Label J j₀ → ratMotions n,
      (∃ P : Label J j₀ → Set (ratPoints (Fin n)),
        IsSolution {x : ratPoints (Fin n) | ‖(x : EuclideanSpace ℝ (Fin n))‖ < r} (labelRow j₀) s P ∧ ∀ i, IsClopen (P i)) ∧
      ∀ U : Set (EuclideanSpace ℝ (Fin n)), ball 0 r ⊆ U → U ⊆ closedBall 0 r →
        (∀ g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), ∀ x ∈ U, g x ∈ U) →
        ∃ P : Label J j₀ → Set (EuclideanSpace ℝ (Fin n)), IsSolution U (labelRow j₀) s P := by
  classical
  haveI : Nonempty J := ⟨j₀⟩
  -- the rotations
  obtain ⟨w, hw, hwb, hwz⟩ := hS.exists_block J (z := ![S.z₀, S.z₁, S.z₂]) fun l => by
    fin_cases l
    · exact hS.z₀_ne
    · exact hS.z₁_ne
    · exact hS.z₂_ne
  have hw₀ : ∀ g, S.rot (w g) S.z₀ = S.z₀ → g = 1 := fun g hg => hwz g 0 hg
  have hw₁ : ∀ g, S.rot (w g) S.z₁ = S.z₁ → g = 1 := fun g hg => hwz g 1 hg
  have hw₂ : ∀ g, S.rot (w g) S.z₂ = S.z₂ → g = 1 := fun g hg => hwz g 2 hg
  -- the numbers
  obtain ⟨L, κ, ε, δ, l₀, hκ, hδ, hl₀, hall⟩ := hS.exists_small hw₀ hw₁ hw₂ hr
  obtain ⟨l, hl, hl'⟩ := exists_rat_btwn hl₀
  have hv : 0 < ‖S.v‖ := norm_pos_iff.2 hS.v_ne_zero
  have hw' : 0 < ‖(l : ℝ) • S.v‖ := by
    rw [norm_smul, Real.norm_of_nonneg hl.le]
    positivity
  have ha : 0 < l * ‖S.v‖ ^ 2 / (2 * κ) := by positivity
  have ha' : l * ‖S.v‖ ^ 2 / κ = 2 * (l * ‖S.v‖ ^ 2 / (2 * κ)) := by field_simp
  obtain ⟨x, hx, hx1, hx2⟩ := exists_irrational_btwn
    (show (l * ‖S.v‖ ^ 2 / (2 * κ)) ^ 2 < (l * ‖S.v‖ ^ 2 / κ) ^ 2 by
      rw [ha']
      exact pow_lt_pow_left₀ (by linarith) ha.le two_ne_zero)
  obtain ⟨y, hy, hy1, hy2⟩ := exists_irrational_btwn
    (show r ^ 2 - 2 * ‖(l : ℝ) • S.v‖ ^ 2 < r ^ 2 - ‖(l : ℝ) • S.v‖ ^ 2 by
      have := pow_pos hw' 2
      linarith)
  obtain ⟨ρ, hρ, hρ', hρi⟩ := exists_irrational_sq (show 0 < l * δ / 2 by positivity)
  have hx0 : 0 < x := lt_of_le_of_lt (sq_nonneg _) hx1
  have hsmall : Small S w L κ ε δ r l (Real.sqrt x) (r ^ 2 - y) ρ :=
    hall l hl hl' _ _ _ (Real.lt_sqrt_of_sq_lt hx1) ((Real.sqrt_lt' (by rw [ha']; linarith)).2 hx2) (by linarith) (by linarith)
      hρ hρ'
  obtain ⟨μ, ρ', hρ'0, hρ'ρ, hρ'i, hHC, hHH, hinner⟩ := hS.exists_center j₀ hw hw₀ hρ
  -- the sets and the motions
  let s : Label J j₀ → ratMotions n := hQ.motions w l μ
  let C : Set (EuclideanSpace ℝ (Fin n)) := {x | ‖x‖ < ρ}
  let C' : Set (EuclideanSpace ℝ (Fin n)) := {x | ‖x‖ < ρ'}
  let H : {j : J // j ≠ j₀} → Set (EuclideanSpace ℝ (Fin n)) := fun j => {x | ‖x - (μ j : ℝ) • S.z₀‖ < ρ'}
  have hs0 : ∀ x : EuclideanSpace ℝ (Fin n), s (Sum.inl (Sum.inl 0)) • x = x := fun _ => rfl
  have hs2 : ∀ x : EuclideanSpace ℝ (Fin n), s (Sum.inl (Sum.inl 2)) • x = S.motion l x := fun _ => rfl
  have hinner' : Expands (innerSources C C' H) (fun _ : J => C \ C') Prod.fst (fun p => s (Sum.inl (Sum.inr p)))
      (1 + 1 / 3) := by
    letI := actionOf (S.rot.comp w)
    exact hinner.congr_smul fun _ _ => rfl
  have hL : (0 : ℝ) < 1 / (1200 * L) := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hsmall.L_pos
    positivity
  have houter : ∀ U : Set (EuclideanSpace ℝ (Fin n)), ball 0 r ⊆ U → U ⊆ closedBall 0 r →
      (∀ g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), ∀ x ∈ U, g x ∈ U) →
      Parts U (S.cap U r (Real.sqrt x) (r ^ 2 - y)) C C' H s ∧
      Expands (outerSources U (S.cap U r (Real.sqrt x) (r ^ 2 - y)) C s)
        (outerTargets U (S.cap U r (Real.sqrt x) (r ^ 2 - y)) C) (fun i => labelRow j₀ (Sum.inl i))
        (fun i => s (Sum.inl i)) (1 + 1 / (1200 * L)) := by
    intro U hU hU' hUinv
    have hcap := hsmall.capSystem hS hw hwb hU hU' hUinv
    have h0 : ∀ x : EuclideanSpace ℝ (Fin n), s (Sum.inl (Sum.inl 2)) • x ∈ C → ‖x - (l : ℝ) • S.z₀‖ < ρ := by
      intro x hx
      rw [← S.norm_motion]
      exact hx
    refine ⟨?_, ?_⟩
    · exact
        { RU := fun x hx => hx.1
          RC := fun x hx hx' => by
            have h1 := hsmall.lt_norm_of_cap hx
            have h2 := hsmall.ρ_le
            change ‖x‖ < ρ at hx'
            linarith
          CU := fun x hx => hU (mem_ball_zero_iff.2 (by
            have h2 := hsmall.ρ_le
            change ‖x‖ < ρ at hx
            linarith))
          CC := fun x hx => by
            change ‖x‖ < ρ' at hx
            change ‖x‖ < ρ
            linarith
          HC := hHC
          HH := hHH
          zU := fun x hx => hU (mem_ball_zero_iff.2 (by
            have h1 := (abs_lt.1 (hsmall.abs_sub_lt (h0 x hx))).2
            have h2 := hsmall.p₄
            linarith))
          zR := fun x hx hx' => by
            have h1 := (abs_lt.1 (hsmall.abs_sub_lt (h0 x hx))).2
            have h2 := hsmall.p₄
            have h3 := hsmall.lt_norm_of_cap hx'
            linarith
          zC := fun x hx hx' => by
            have h1 := (abs_lt.1 (hsmall.abs_sub_lt (h0 x hx))).1
            have h2 := hsmall.p₃
            have h3 := mul_le_mul_of_nonneg_left hsmall.norm₀ hsmall.l_pos.le
            change ‖x‖ < ρ at hx'
            linarith
          one := hs0
          rot := fun x => by
            have h1 : ‖(s (Sum.inl (Sum.inr (j₀, 0))))⁻¹ • x‖ = ‖x‖ := by
              change ‖(S.rot (w (Paper4.rot j₀ 0))).symm x‖ = ‖x‖
              exact LinearIsometryEquiv.norm_map _ _
            change ‖(s (Sum.inl (Sum.inr (j₀, 0))))⁻¹ • x‖ < ρ' ↔ ‖x‖ < ρ'
            rw [h1]
          tr := fun j x => by
            change ‖x‖ < ρ' ↔ ‖(Rational.shift (ratPoints_neg (ratPoints_smul (μ j) hQ.z₀_mem)))⁻¹ • x -
              (μ j : ℝ) • S.z₀‖ < ρ'
            rw [Rational.shift_inv_smul, sub_neg_eq_add, add_sub_cancel_right] }
    · letI := actionOf (S.rot.comp w)
      refine hcap.expands hs0 (fun x => ?_) hs2 fun p x => rfl
      change S.rot (of true) x = S.rot (w (rotB J)) x
      rw [hwb]
  refine ⟨s, ?_, fun U hU hU' hUinv => ?_⟩
  · -- the rational ball
    obtain ⟨h1, h2⟩ := houter (ball 0 r) subset_rfl ball_subset_closedBall fun g x hx => by
      rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
      exact mem_ball_zero_iff.1 hx
    have hU : ((↑) : ratPoints (Fin n) → EuclideanSpace ℝ (Fin n)) ⁻¹' ball 0 r =
        {x : ratPoints (Fin n) | ‖(x : EuclideanSpace ℝ (Fin n))‖ < r} := by
      ext z
      change (z : EuclideanSpace ℝ (Fin n)) ∈ ball 0 r ↔ ‖(z : EuclideanSpace ℝ (Fin n))‖ < r
      exact mem_ball_zero_iff
    have hUc := isClopen_trace_sphere hsph
    have hball : ∀ (c : EuclideanSpace ℝ (Fin n)) (hc : c ∈ ratPoints (Fin n)) (ρ : ℝ), Irrational (ρ ^ 2) →
        IsClopen (((↑) : ratPoints (Fin n) → EuclideanSpace ℝ (Fin n)) ⁻¹' {x | ‖x - c‖ < ρ}) :=
      fun c hc ρ h => isClopen_trace_ball hc h
    have hball0 : ∀ ρ : ℝ, Irrational (ρ ^ 2) →
        IsClopen (((↑) : ratPoints (Fin n) → EuclideanSpace ℝ (Fin n)) ⁻¹' {x | ‖x‖ < ρ}) := fun ρ h => by
      have h3 := hball 0 ratPoints_zero ρ h
      simpa only [sub_zero] using h3
    have h3 := (h1.comap (f := ((↑) : ratPoints (Fin n) → EuclideanSpace ℝ (Fin n))) (fun _ _ => rfl)
      Subtype.val_injective).exists_clopen_solution hL (by norm_num : (0 : ℝ) < 1 / 3)
      (h2.comap (s' := fun i => s (Sum.inl i)) Subtype.val_injective fun _ _ => rfl)
      (hinner'.comap (s' := fun p => s (Sum.inl (Sum.inr p))) Subtype.val_injective fun _ _ => rfl)
      (by rw [hU]; exact hUc) ?_ (hball0 ρ hρi) (hball0 ρ' hρ'i)
      fun j => hball _ (ratPoints_smul (μ j) hQ.z₀_mem) ρ' hρ'i
    · rwa [hU] at h3
    · have e : ((↑) : ratPoints (Fin n) → EuclideanSpace ℝ (Fin n)) ⁻¹'
          S.cap (ball 0 r) r (Real.sqrt x) (r ^ 2 - y) =
          (((↑) : ratPoints (Fin n) → EuclideanSpace ℝ (Fin n)) ⁻¹' ball 0 r) ∩
            ({z | ‖S.b (z : EuclideanSpace ℝ (Fin n)) - z‖ < Real.sqrt x} ∩
              {x | y < ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2}) := by
        ext z
        change (_ ∧ _ ∧ r ^ 2 - ‖(z : EuclideanSpace ℝ (Fin n))‖ ^ 2 < r ^ 2 - y) ↔ _
        rw [sub_lt_sub_iff_left]
        rfl
      rw [e, hU]
      refine hUc.inter ((isClopen_trace_axis (hQ.rot_mem _) ?_).inter (isClopen_trace_shell hy))
      rw [Real.sq_sqrt hx0.le]
      exact hx
  · -- the real ball
    obtain ⟨h1, h2⟩ := houter U hU hU' hUinv
    exact h1.exists_solution hL (by norm_num : (0 : ℝ) < 1 / 3) h2 hinner'

end RotationData

end Paper4
