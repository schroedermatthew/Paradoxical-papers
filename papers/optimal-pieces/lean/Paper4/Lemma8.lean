import Paper4.Solutions
import Paper4.Neighbors

/-!
# Paper 4: Lemma 8 for the graph of Section 5.5

The count in `Paper4/CapExpansion.lean` uses only the hypotheses in the structure `CapSystem`. Here we state its result for the
graph of the text, with the numbers of Section 5.4. All motions are rational. So a target in the rational ball has the same
neighbors there as in the open real ball, and the count holds for the rational ball too.
-/

namespace Paper4

open MulAction FreeGroup Metric
open scoped RealInnerProductSpace

variable {V J : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The `3 m` motions of the graph `G` in Section 5.5: the identity, `b` and `t` for row zero, and three rotations `a_{j,i}` for each
of the other rows. -/
noncomputable def capMotions (S : RotationData V) (w : Rot J →* FreeGroup Bool) (l : ℝ) : Fin 3 ⊕ (J × Fin 3) → V ≃ᵢ V :=
  Sum.elim ![1, S.b.toIsometryEquiv, S.motion l] fun p => (S.rot (w (rot p.1 p.2))).toIsometryEquiv

/-- The row of a label. Row zero is `none`. -/
def capRow (J : Type*) : Fin 3 ⊕ (J × Fin 3) → Option J := Sum.elim (fun _ => none) fun p => some p.1

/-- The sources of the graph: the points of the ball `U` outside of the cap set `R`, of the ball `β` at the center and of the ball
`B = t⁻¹ β`. -/
def capSources (U R β : Set V) (t : V ≃ᵢ V) : Set V := {x | x ∈ U ∧ x ∉ R ∧ x ∉ β ∧ t x ∉ β}

/-- The targets of the graph: `U \ (R ∪ β)` in row zero and `U \ β` in the other rows. -/
def capTargets (U R β : Set V) (o : Option J) : Set V := {x | x ∈ U ∧ x ∉ β ∧ (o = none → x ∉ R)}

/-- Lemma 8 for the open and for the closed real ball, in any finite-dimensional Euclidean space. -/
theorem card_nbhd_capGraph [FiniteDimensional ℝ V] [Fintype J] [Nonempty J] {S : RotationData V} (hS : S.Good)
    {w : Rot J →* FreeGroup Bool} (hw : Function.Injective w) (hwb : w (rotB J) = of true)
    (hw₀ : ∀ g, S.rot (w g) S.z₀ = S.z₀ → g = 1) (hw₁ : ∀ g, S.rot (w g) S.z₁ = S.z₁ → g = 1)
    (hw₂ : ∀ g, S.rot (w g) S.z₂ = S.z₂ → g = 1) {r : ℝ} (hr : 0 < r) :
    ∃ (L : ℕ) (κ δ l₀ : ℝ), 1 ≤ L ∧ 0 < κ ∧ 0 < δ ∧ 0 < l₀ ∧ (∀ y, ∃ i < L, κ * ‖S.b y - y‖ ≤ ⟪(S.b ^ i) y, S.v⟫) ∧
      ∀ l, 0 < l → l < l₀ → ∀ α₁ α₂ ϱ, l * ‖S.v‖ ^ 2 / (2 * κ) < α₁ → α₁ < l * ‖S.v‖ ^ 2 / κ →
        ‖l • S.v‖ ^ 2 < α₂ → α₂ < 2 * ‖l • S.v‖ ^ 2 → 0 < ϱ → ϱ < l * δ / 2 →
          ∀ U : Set V, U = ball 0 r ∨ U = closedBall 0 r → ∀ F : Finset (Option J × V),
            (∀ q ∈ F, q.2 ∈ capTargets U (S.cap U r α₁ α₂) {x | ‖x‖ < ϱ} q.1) →
              (1 + 1 / (12 * (100 * L))) * (F.card : ℝ) ≤
                (nbhd (capSources U (S.cap U r α₁ α₂) {x | ‖x‖ < ϱ} (S.motion l)) (capRow J) (capMotions S w l) F).card := by
  classical
  obtain ⟨L, κ, ε, δ, l₀, hκ, hδ, hl₀, hall⟩ := hS.exists_small hw₀ hw₁ hw₂ hr
  have hv : 0 < ‖S.v‖ := norm_pos_iff.2 hS.v_ne_zero
  -- one choice of the numbers shows that `L` and `κ` are as in (13)
  have hL : 1 ≤ L ∧ ∀ y, ∃ i < L, κ * ‖S.b y - y‖ ≤ ⟪(S.b ^ i) y, S.v⟫ := by
    have h1 : 0 < l₀ / 2 := by linarith
    have h2 : 0 < l₀ / 2 * ‖S.v‖ ^ 2 / (2 * κ) := by positivity
    have h3 : l₀ / 2 * ‖S.v‖ ^ 2 / κ = 2 * (l₀ / 2 * ‖S.v‖ ^ 2 / (2 * κ)) := by field_simp
    have h4 : 0 < ‖(l₀ / 2) • S.v‖ := by
      rw [norm_smul, Real.norm_of_nonneg h1.le]
      positivity
    have h5 := pow_pos h4 2
    have h6 := hall (l₀ / 2) h1 (by linarith) (3 / 2 * (l₀ / 2 * ‖S.v‖ ^ 2 / (2 * κ))) (3 / 2 * ‖(l₀ / 2) • S.v‖ ^ 2)
      (l₀ / 2 * δ / 4) (by linarith) (by rw [h3]; linarith) (by linarith) (by linarith) (by positivity) (by
        have : 0 < l₀ / 2 * δ := by positivity
        linarith)
    exact ⟨h6.L_pos, h6.good⟩
  refine ⟨L, κ, δ, l₀, hL.1, hκ, hδ, hl₀, hL.2, ?_⟩
  intro l hl hl' α₁ α₂ ϱ h1 h2 h3 h4 h5 h6 U hU F hF
  have hsmall := hall l hl hl' α₁ α₂ ϱ h1 h2 h3 h4 h5 h6
  have hUU : ball 0 r ⊆ U ∧ U ⊆ closedBall 0 r ∧ ∀ g : V ≃ₗᵢ[ℝ] V, ∀ x ∈ U, g x ∈ U := by
    rcases hU with rfl | rfl
    · refine ⟨subset_rfl, ball_subset_closedBall, fun g x hx => ?_⟩
      rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
      exact mem_ball_zero_iff.1 hx
    · refine ⟨ball_subset_closedBall, subset_rfl, fun g x hx => ?_⟩
      rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
      exact mem_closedBall_zero_iff.1 hx
  letI := actionOf (S.rot.comp w)
  have hcap := hsmall.capSystem hS hw hwb hUU.1 hUU.2.1 hUU.2.2
  let j₀ : J := Classical.arbitrary J
  let s : Label J j₀ → V ≃ᵢ V := Sum.elim (capMotions S w l) fun _ => 1
  have h7 := hcap.expands (j₀ := j₀) (s := s) (fun _ => rfl) (fun x => by
    change S.b x = S.rot (w (rotB J)) x
    rw [hwb]
    rfl) (fun _ => rfl) fun _ _ => rfl
  have h8 := (expands_iff.1 h7).2 F hF
  rw [show (12 * (100 * L) : ℝ) = 1200 * L by ring]
  exact h8

/-- The motions of the graph and their inverses preserve the rational points. -/
theorem capMotions_inv_mem {n : ℕ} {S : RotationData (EuclideanSpace ℝ (Fin n))} (hQ : S.Rational) {w : Rot J →* FreeGroup Bool}
    (l : ℚ) (i : Fin 3 ⊕ (J × Fin 3)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ratPoints (Fin n)) :
    (capMotions S w l i)⁻¹ • x ∈ ratPoints (Fin n) := by
  rcases i with a | p
  · fin_cases a
    · exact hx
    · exact hQ.rot_symm_mem _ hx
    · change (S.motion l).symm x ∈ _
      rw [S.motion_symm_apply]
      exact hQ.rot_symm_mem _ (ratPoints_sub hx (ratPoints_smul l hQ.v_mem))
  · exact hQ.rot_symm_mem _ hx

/-- **Lemma 8 (sets of targets).** Let `b`, `σ`, `e` and `v` be as in Lemma 6, and let `w` choose the free generators of the group
`Λ` in (12). There are numbers `L`, `κ` as in (13) such that the following holds for all sufficiently small rational `l > 0`, for all
`α₁` and `α₂` in the intervals of Section 5.4 and for all sufficiently small radii `ϱ` of the ball at the center. Let `P` be the open
ball, the closed ball or the rational ball of radius `r`. In the graph `G` of Section 5.5 every finite set `F` of targets has at
least `(1 + 1 / (12 M)) |F|` neighbors, where `M = 100 L`. -/
theorem lemma8 {n : ℕ} [Fintype J] [Nonempty J] {S : RotationData (EuclideanSpace ℝ (Fin n))} (hS : S.Good) (hQ : S.Rational)
    {w : Rot J →* FreeGroup Bool} (hw : Function.Injective w) (hwb : w (rotB J) = of true)
    (hw₀ : ∀ g, S.rot (w g) S.z₀ = S.z₀ → g = 1) (hw₁ : ∀ g, S.rot (w g) S.z₁ = S.z₁ → g = 1)
    (hw₂ : ∀ g, S.rot (w g) S.z₂ = S.z₂ → g = 1) {r : ℝ} (hr : 0 < r) :
    ∃ (L : ℕ) (κ δ l₀ : ℝ), 1 ≤ L ∧ 0 < κ ∧ 0 < δ ∧ 0 < l₀ ∧ (∀ y, ∃ i < L, κ * ‖S.b y - y‖ ≤ ⟪(S.b ^ i) y, S.v⟫) ∧
      ∀ l : ℚ, 0 < l → (l : ℝ) < l₀ → ∀ α₁ α₂ ϱ, l * ‖S.v‖ ^ 2 / (2 * κ) < α₁ → α₁ < l * ‖S.v‖ ^ 2 / κ →
        ‖(l : ℝ) • S.v‖ ^ 2 < α₂ → α₂ < 2 * ‖(l : ℝ) • S.v‖ ^ 2 → 0 < ϱ → ϱ < l * δ / 2 →
          ∀ P : Set (EuclideanSpace ℝ (Fin n)), P = ball 0 r ∨ P = closedBall 0 r ∨ P = {x | x ∈ ratPoints (Fin n) ∧ ‖x‖ < r} →
            ∀ F : Finset (Option J × EuclideanSpace ℝ (Fin n)),
              (∀ q ∈ F, q.2 ∈ capTargets P (S.cap P r α₁ α₂) {x | ‖x‖ < ϱ} q.1) →
                (1 + 1 / (12 * (100 * L))) * (F.card : ℝ) ≤
                  (nbhd (capSources P (S.cap P r α₁ α₂) {x | ‖x‖ < ϱ} (S.motion l)) (capRow J) (capMotions S w l) F).card := by
  classical
  obtain ⟨L, κ, δ, l₀, hL, hκ, hδ, hl₀, hgood, h⟩ := card_nbhd_capGraph hS hw hwb hw₀ hw₁ hw₂ hr
  refine ⟨L, κ, δ, l₀, hL, hκ, hδ, hl₀, hgood, fun l hl hl' α₁ α₂ ϱ h1 h2 h3 h4 h5 h6 P hP F hF => ?_⟩
  have h7 := h l (by exact_mod_cast hl) hl' α₁ α₂ ϱ h1 h2 h3 h4 h5 h6
  rcases hP with rfl | rfl | rfl
  · exact h7 _ (Or.inl rfl) F hF
  · exact h7 _ (Or.inr rfl) F hF
  · -- in the rational ball the targets have the same neighbors as in the open ball
    refine (h7 _ (Or.inl rfl) F fun q hq => ?_).trans ?_
    · obtain ⟨h8, h9, h10⟩ := hF q hq
      exact ⟨mem_ball_zero_iff.2 h8.2, h9, fun e h11 => h10 e ⟨h8, h11.2⟩⟩
    · refine Nat.cast_le.2 (Finset.card_le_card fun x hx => ?_)
      obtain ⟨q, hq, h8⟩ := mem_nbhd.1 hx
      obtain ⟨i, hi, ⟨h9, h10, h11⟩, rfl⟩ := mem_srcs.1 h8
      have h12 := capMotions_inv_mem hQ (w := w) l i (hF q hq).1.1
      exact mem_nbhd.2 ⟨q, hq, mem_srcs.2 ⟨i, hi, ⟨⟨h12, mem_ball_zero_iff.1 h9⟩, fun h13 => h10 ⟨h9, h13.2⟩, h11⟩, rfl⟩⟩

end Paper4
