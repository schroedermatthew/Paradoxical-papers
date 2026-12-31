import Paper4.CapExpansion
import Paper4.RotationSystem
import Paper4.GoodDirections

/-!
# Paper 4: the cap set and the small balls (Sections 5.3 and 5.4)

We verify the hypotheses of the count in Section 6 for the motion `t x = τ x + l v` with a small number `l > 0`. The cap set
consists of the points of the ball that are close to the axis of `b` and close to the sphere. We measure the distance from
the axis by `‖b y - y‖`. The sources of the center form a small ball around the point `l z₀`.
-/

namespace Paper4

open FreeGroup
open scoped RealInnerProductSpace

/-- The action through a homomorphism into the linear isometries. -/
@[reducible] def actionOf {Λ V : Type*} [Group Λ] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (φ : Λ →* (V ≃ₗᵢ[ℝ] V)) : MulAction Λ V where
  smul g x := φ g x
  one_smul x := by
    change φ 1 x = x
    rw [_root_.map_one]
    rfl
  mul_smul g h x := by
    change φ (g * h) x = φ g (φ h x)
    rw [_root_.map_mul]
    rfl

namespace RotationData

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (S : RotationData V)

/-- The motion `x ↦ τ x + l v`. -/
def motion (l : ℝ) : V ≃ᵢ V := S.τ.toIsometryEquiv.trans (IsometryEquiv.addRight (l • S.v))

theorem motion_apply (l : ℝ) (x : V) : S.motion l x = S.τ x + l • S.v := rfl

theorem motion_symm_apply (l : ℝ) (y : V) : (S.motion l).symm y = S.τ.symm (y - l • S.v) := by
  rw [sub_eq_add_neg]
  rfl

/-- The cap set `R`. The numbers `A` and `D` are the numbers `α₁` and `α₂` of the text. -/
def cap (U : Set V) (r A D : ℝ) : Set V := {x | x ∈ U ∧ ‖S.b x - x‖ < A ∧ r ^ 2 - ‖x‖ ^ 2 < D}

theorem τ_z₀ : S.τ S.z₀ = -S.v := by simp [z₀]

theorem τ_z₁ : S.τ S.z₁ = S.z₀ - S.v := by simp [z₁]

theorem τ_z₂ : S.τ S.z₂ = S.b S.z₀ - S.v := by simp [z₂]

theorem norm_motion (l : ℝ) (x : V) : ‖S.motion l x‖ = ‖x - l • S.z₀‖ := by
  rw [← S.τ.norm_map (x - l • S.z₀), map_sub, map_smul, S.τ_z₀, motion_apply]
  congr 1
  rw [smul_neg, sub_neg_eq_add]

theorem norm_motion_motion (l : ℝ) (x : V) : ‖S.motion l (S.motion l x)‖ = ‖x - l • S.z₁‖ := by
  rw [norm_motion, ← S.τ.norm_map (x - l • S.z₁), map_sub, map_smul, S.τ_z₁, motion_apply]
  congr 1
  rw [smul_sub]
  abel

theorem norm_motion_b_motion (l : ℝ) (x : V) : ‖S.motion l (S.b.symm (S.motion l x))‖ = ‖x - l • S.z₂‖ := by
  rw [norm_motion, ← S.b.norm_map, map_sub, LinearIsometryEquiv.apply_symm_apply, map_smul,
    ← S.τ.norm_map (x - l • S.z₂), map_sub, map_smul, S.τ_z₂, motion_apply]
  congr 1
  rw [smul_sub]
  abel

theorem motion_e₁ (l : ℝ) : S.motion l (l • S.e₁) = l • S.e₂ := by
  rw [motion_apply, map_smul, v, smul_sub]
  abel

theorem motion_symm_eq (l : ℝ) (y : V) : (S.motion l).symm y = S.τ.symm (y - l • S.e₂) + l • S.e₁ := by
  rw [motion_symm_apply, v, smul_sub, ← map_smul, LinearIsometryEquiv.symm_apply_eq, map_add,
    LinearIsometryEquiv.apply_symm_apply]
  abel

/-- `t⁻¹ b t` is the rotation `τ⁻¹ b τ` about the point `l e₁`. -/
theorem motion_conj {l : ℝ} (hS : S.Good) (u : V) :
    (S.motion l).symm (S.b (S.motion l (l • S.e₁ + u))) = l • S.e₁ + S.τ.symm (S.b (S.τ u)) := by
  have h1 : S.motion l (l • S.e₁ + u) = l • S.e₂ + S.τ u := by
    rw [motion_apply, map_add, map_smul, v, smul_sub]
    abel
  rw [h1, map_add, map_smul, hS.fix_e₂, motion_symm_eq, add_sub_cancel_left, add_comm]

variable {S}

section Two

/-- The homomorphism that sends the two letters to `b` and to `τ⁻¹ b τ`. -/
def pairHom : FreeGroup Bool →* FreeGroup Bool :=
  FreeGroup.lift fun k => cond k (of true) ((of false)⁻¹ * of true * of false)

theorem pairHom_injective : Function.Injective pairHom := by
  let j : Bool → ℕ := fun k => cond k 1 0
  have hj : Function.Injective j := by decide
  have h1 : pairHom = (MulAut.conj (of false : FreeGroup Bool)⁻¹).toMonoidHom.comp
      (FreeGroup.lift fun k => of false ^ j k * of true * (of false ^ j k)⁻¹) := by
    refine FreeGroup.ext_hom _ _ fun k => ?_
    rw [pairHom, MonoidHom.comp_apply, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    change _ = MulAut.conj (of false : FreeGroup Bool)⁻¹ _
    rw [MulAut.conj_apply]
    cases k
    · simp [j]
    · simp only [cond_true, j, pow_one]
      group
  rw [h1]
  exact (MulAut.conj (of false : FreeGroup Bool)⁻¹).injective.comp (injective_conjugates hj)

/-- **Lemma 5 for `b` and `t⁻¹ b t`.** Away from the point `l e₁` the two motions act like two free rotations. -/
theorem Good.two (hS : S.Good) (l : ℝ) {Y₁ Y₂ Y₃ : Finset V} (h1 : l • S.e₁ ∉ Y₁) (h2 : l • S.e₁ ∉ Y₂)
    (h3 : ∀ x ∈ Y₂, x ∉ Y₃ → (S.motion l).symm (S.b (S.motion l x)) ∈ Y₂) {T : Finset V} (hT1 : T ⊆ Y₁) (hT2 : T ⊆ Y₂)
    {E : Finset V} (hE : ∀ x ∈ Y₁, x ∉ E → S.b x ∈ Y₁) : T.card ≤ E.card + Y₃.card := by
  classical
  let s : Bool → Equiv.Perm V := fun k =>
    cond k S.b.toEquiv (((S.motion l).toEquiv.trans S.b.toEquiv).trans (S.motion l).toEquiv.symm)
  have hs : ∀ (g : FreeGroup Bool) (u : V), FreeGroup.lift s g (l • S.e₁ + u) = l • S.e₁ + S.rot (pairHom g) u := by
    intro g
    induction g using FreeGroup.induction_on with
    | one => intro u; simp
    | of k =>
      intro u
      rw [FreeGroup.lift_apply_of, pairHom, FreeGroup.lift_apply_of]
      cases k
      · change (S.motion l).symm (S.b (S.motion l (l • S.e₁ + u))) = _
        rw [S.motion_conj hS]
        simp only [cond_false]
        rw [rot_mul_apply, rot_mul_apply, _root_.map_inv]
        rfl
      · change S.b (l • S.e₁ + u) = _
        rw [map_add, map_smul, hS.fix_e₁]
        rfl
    | inv_of k ih =>
      intro u
      have h4 := ih (S.rot (pairHom (of k))⁻¹ u)
      rw [_root_.map_inv, _root_.map_inv, Equiv.Perm.inv_eq_iff_eq, h4]
      congr 1
      rw [← rot_mul_apply, mul_inv_cancel, _root_.map_one]
      rfl
    | mul x y hx hy =>
      intro u
      rw [_root_.map_mul, Equiv.Perm.mul_apply, hy, hx, _root_.map_mul, rot_mul_apply]
  have hcyc : ∀ x ∈ Y₁ ∪ Y₂, IsCyclic ((MulAction.stabilizer (Equiv.Perm V) x).comap (FreeGroup.lift s)) := by
    intro x hx
    have hx0 : x - l • S.e₁ ≠ 0 := by
      intro h4
      rw [sub_eq_zero.1 h4] at hx
      exact (Finset.mem_union.1 hx).elim h1 h2
    have h4 : ∀ g ∈ (MulAction.stabilizer (Equiv.Perm V) x).comap (FreeGroup.lift s),
        S.rot (pairHom g) (x - l • S.e₁) = x - l • S.e₁ := by
      intro g hg
      have h5 : FreeGroup.lift s g x = x := hg
      have h6 := hs g (x - l • S.e₁)
      rw [add_sub_cancel, h5] at h6
      rw [eq_sub_iff_add_eq, add_comm]
      exact h6.symm
    refine isCyclic_of_commute fun g hg g' hg' => pairHom_injective ?_
    rw [_root_.map_mul, _root_.map_mul]
    exact hS.comm _ hx0 _ _ (h4 g hg) (h4 g' hg')
  -- Lemma 5 for `b` and `t⁻¹ b t`
  have key := lemma5_of_mem (g₁ := s true) (g₂ := s false) Y₁ Y₂ (by
    have e : (fun k : Bool => cond k (s true) (s false)) = s := funext fun k => by cases k <;> rfl
    rwa [e])
  have c1 : (Y₁.filter fun x => s true • x ∉ Y₁).card ≤ E.card := Finset.card_le_card fun x hx => by
    obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hx
    by_contra h6
    exact h5 (hE x h4 h6)
  have c2 : (Y₂.filter fun x => s false • x ∉ Y₂).card ≤ Y₃.card := Finset.card_le_card fun x hx => by
    obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hx
    by_contra h6
    exact h5 (h3 x h4 h6)
  exact (Finset.card_le_card (Finset.subset_inter hT1 hT2)).trans (key.trans (Nat.add_le_add c1 c2))

end Two

end RotationData

end Paper4
