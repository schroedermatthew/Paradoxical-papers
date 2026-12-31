import Paper4.Blocks

/-!
# Paper 4: sums of blocks (Lemma 6)
-/

namespace Paper4

open FreeGroup
open scoped RealInnerProductSpace

section Glue

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A vector with two groups of coordinates. -/
def join (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) : EuclideanSpace ℝ (ι ⊕ κ) :=
  WithLp.toLp 2 (Sum.elim x y)

/-- The first group of coordinates. -/
def fstPart (x : EuclideanSpace ℝ (ι ⊕ κ)) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => x (Sum.inl i)

/-- The second group of coordinates. -/
def sndPart (x : EuclideanSpace ℝ (ι ⊕ κ)) : EuclideanSpace ℝ κ := WithLp.toLp 2 fun i => x (Sum.inr i)

@[simp] theorem fstPart_join (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) : fstPart (join x y) = x := rfl

@[simp] theorem sndPart_join (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) : sndPart (join x y) = y := rfl

theorem join_parts (x : EuclideanSpace ℝ (ι ⊕ κ)) : join (fstPart x) (sndPart x) = x := by
  ext i
  rcases i with i | i <;> rfl

theorem exists_join (x : EuclideanSpace ℝ (ι ⊕ κ)) : ∃ y z, x = join y z := ⟨_, _, (join_parts x).symm⟩

theorem join_inj {x x' : EuclideanSpace ℝ ι} {y y' : EuclideanSpace ℝ κ} : join x y = join x' y' ↔ x = x' ∧ y = y' :=
  ⟨fun h => ⟨congrArg fstPart h, congrArg sndPart h⟩, fun h => by rw [h.1, h.2]⟩

theorem join_add (x x' : EuclideanSpace ℝ ι) (y y' : EuclideanSpace ℝ κ) :
    join (x + x') (y + y') = join x y + join x' y' := by
  ext i
  rcases i with i | i <;> rfl

theorem join_sub (x x' : EuclideanSpace ℝ ι) (y y' : EuclideanSpace ℝ κ) :
    join (x - x') (y - y') = join x y - join x' y' := by
  ext i
  rcases i with i | i <;> rfl

theorem join_neg (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) : join (-x) (-y) = -join x y := by
  ext i
  rcases i with i | i <;> rfl

theorem join_smul (c : ℝ) (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) : join (c • x) (c • y) = c • join x y := by
  ext i
  rcases i with i | i <;> rfl

theorem inner_join (x x' : EuclideanSpace ℝ ι) (y y' : EuclideanSpace ℝ κ) :
    ⟪join x y, join x' y'⟫ = ⟪x, x'⟫ + ⟪y, y'⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_sum_type]
  rfl

theorem norm_join (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) : ‖join x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_join, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- The first block as a subspace of the sum. -/
def inlMap (ι κ : Type*) [Fintype ι] [Fintype κ] : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ (ι ⊕ κ) where
  toFun x := join x 0
  map_add' x x' := by rw [← join_add, add_zero]
  map_smul' c x := by rw [RingHom.id_apply, ← join_smul, smul_zero]

/-- The second block as a subspace of the sum. -/
def inrMap (ι κ : Type*) [Fintype ι] [Fintype κ] : EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ (ι ⊕ κ) where
  toFun y := join 0 y
  map_add' y y' := by rw [← join_add, add_zero]
  map_smul' c y := by rw [RingHom.id_apply, ← join_smul, smul_zero]

/-- Two linear isometries act on the two groups of coordinates. -/
noncomputable def sumIso (f : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ κ ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ) :
    EuclideanSpace ℝ (ι ⊕ κ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι ⊕ κ) where
  toFun x := join (f (fstPart x)) (g (sndPart x))
  invFun x := join (f.symm (fstPart x)) (g.symm (sndPart x))
  map_add' x y := by
    rw [← join_add, ← map_add, ← map_add]
    rfl
  map_smul' c x := by
    rw [RingHom.id_apply, ← join_smul, ← map_smul, ← map_smul]
    rfl
  left_inv x := by simp [join_parts]
  right_inv x := by simp [join_parts]
  norm_map' x := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    change ‖join (f (fstPart x)) (g (sndPart x))‖ ^ 2 = ‖x‖ ^ 2
    rw [norm_join, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, ← norm_join, join_parts]

@[simp] theorem sumIso_join (f : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (g : EuclideanSpace ℝ κ ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    sumIso f g (join x y) = join (f x) (g y) := rfl

/-- The same as a homomorphism. -/
noncomputable def sumHom (ι κ : Type*) [Fintype ι] [Fintype κ] : (EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) ×
    (EuclideanSpace ℝ κ ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ) →* (EuclideanSpace ℝ (ι ⊕ κ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι ⊕ κ)) where
  toFun p := sumIso p.1 p.2
  map_one' := LinearIsometryEquiv.ext fun x => join_parts x
  map_mul' _ _ := rfl

end Glue

namespace RotationData

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The sum of two systems of rotations. -/
noncomputable def sum (S : RotationData (EuclideanSpace ℝ ι)) (S' : RotationData (EuclideanSpace ℝ κ)) :
    RotationData (EuclideanSpace ℝ (ι ⊕ κ)) where
  rot := (sumHom ι κ).comp (S.rot.prod S'.rot)
  e₁ := join S.e₁ S'.e₁
  e₂ := join S.e₂ S'.e₂

variable {S : RotationData (EuclideanSpace ℝ ι)} {S' : RotationData (EuclideanSpace ℝ κ)}

theorem sum_rot (g : FreeGroup Bool) (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    (S.sum S').rot g (join x y) = join (S.rot g x) (S'.rot g y) := rfl

theorem sum_b (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) : (S.sum S').b (join x y) = join (S.b x) (S'.b y) := rfl

theorem sum_b_symm (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    (S.sum S').b.symm (join x y) = join (S.b.symm x) (S'.b.symm y) := rfl

theorem sum_b_zpow (j : ℤ) (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    ((S.sum S').b ^ j) (join x y) = join ((S.b ^ j) x) ((S'.b ^ j) y) := by
  rw [← rot_zpow, ← rot_zpow, ← rot_zpow, sum_rot]

theorem sum_τ_symm (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    (S.sum S').τ.symm (join x y) = join (S.τ.symm x) (S'.τ.symm y) := rfl

theorem sum_v : (S.sum S').v = join S.v S'.v := (join_sub _ _ _ _).symm

theorem sum_z₀ : (S.sum S').z₀ = join S.z₀ S'.z₀ := by
  rw [z₀, sum_v, sum_τ_symm, ← join_neg]
  rfl

theorem sum_z₁ : (S.sum S').z₁ = join S.z₁ S'.z₁ := by
  rw [z₁, sum_v, sum_z₀, ← join_sub, sum_τ_symm]
  rfl

theorem sum_z₂ : (S.sum S').z₂ = join S.z₂ S'.z₂ := by
  rw [z₂, sum_v, sum_z₀, sum_b, ← join_sub, sum_τ_symm]
  rfl

theorem sum_b_eq {x : EuclideanSpace ℝ ι} {y : EuclideanSpace ℝ κ} :
    (S.sum S').b (join x y) = join x y ↔ S.b x = x ∧ S'.b y = y := by rw [sum_b, join_inj]

/-- **Sums of blocks.** The number `C` belongs to the second block: on the orthogonal complement of the axis `b + b⁻¹` is
multiplication by `2 C`. In the first block `2 C` is not an eigenvalue of `b + b⁻¹`. -/
theorem Strong.sum (h : S.Strong) (h' : S'.Strong) {C : ℝ}
    (hC : ∀ y ∈ (axisOf S'.b)ᗮ, S'.b y + S'.b.symm y = (2 * C) • y)
    (hS : ∀ w : EuclideanSpace ℝ ι, S.b w + S.b.symm w = (2 * C) • w → w = 0) : (S.sum S').Strong := by
  constructor
  · intro x hx g g' hg hg'
    obtain ⟨y, z, rfl⟩ := exists_join x
    rw [sum_rot, join_inj] at hg hg'
    by_cases hy : y = 0
    · have hz : z ≠ 0 := by
        rintro rfl
        refine hx ?_
        rw [hy]
        ext i
        rcases i with i | i <;> rfl
      exact h'.comm z hz g g' hg.2 hg'.2
    · exact h.comm y hy g g' hg.1 hg'.1
  · intro x j hj hx
    obtain ⟨y, z, rfl⟩ := exists_join x
    rw [sum_rot, join_inj] at hx
    exact sum_b_eq.2 ⟨h.fix y j hj hx.1, h'.fix z j hj hx.2⟩
  · exact fun h1 => h.e₁_ne (congrArg fstPart h1)
  · exact sum_b_eq.2 ⟨h.fix_e₁, h'.fix_e₁⟩
  · exact sum_b_eq.2 ⟨h.fix_e₂, h'.fix_e₂⟩
  · intro x hx
    obtain ⟨y, z, rfl⟩ := exists_join x
    obtain ⟨h1, h2⟩ := sum_b_eq.1 hx
    rw [sum_v, inner_join, h.perp y h1, h'.perp z h2, add_zero]
  · -- the images of `v` span the complement of the axis
    intro x hx
    obtain ⟨y, z, rfl⟩ := exists_join x
    have hy : y ∈ (axisOf S.b)ᗮ := mem_axisOf_orthogonal.2 fun e he => by
      have h1 := mem_axisOf_orthogonal.1 hx (join e 0) (sum_b_eq.2 ⟨he, map_zero _⟩)
      rwa [inner_join, inner_zero_right, add_zero] at h1
    have hz : z ∈ (axisOf S'.b)ᗮ := mem_axisOf_orthogonal.2 fun e he => by
      have h1 := mem_axisOf_orthogonal.1 hx (join 0 e) (sum_b_eq.2 ⟨map_zero _, he⟩)
      rwa [inner_join, inner_zero_right, zero_add] at h1
    set F := shifts (S.sum S').b (S.sum S').v with hF
    have hv : join S.v S'.v ∈ F := sum_v (S := S) (S' := S') ▸ self_mem_shifts _ _
    -- the map `D = b + b⁻¹ - 2 C` vanishes on the new plane, so the span contains `D v`
    let D : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
      (S.b.toLinearEquiv : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) + (S.b.symm.toLinearEquiv : _ →ₗ[ℝ] _) -
        (2 * C) • LinearMap.id
    have hD : ∀ w, D w = S.b w + S.b.symm w - (2 * C) • w := fun w => rfl
    have h1 : join (D S.v) 0 ∈ F := by
      have h2 := sub_mem (add_mem (apply_mem_shifts hv) (symm_apply_mem_shifts hv)) (Submodule.smul_mem _ (2 * C) hv)
      rwa [sum_b, sum_b_symm, ← join_add, ← join_smul, ← join_sub, hC _ (mem_axisOf_orthogonal.2 h'.perp), sub_self, ← hD] at h2
    -- the images of `D v` under the powers of `b` span the image of `D`
    have h2 : (shifts S.b S.v).map D ≤ F.comap (inlMap ι κ) := by
      rw [shifts, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      have h3 := zpow_apply_mem_shifts h1 j
      have h4 : (S.b ^ j) (D S.v) = D ((S.b ^ j) S.v) := by
        have h5 : S.b ^ j * S.b = S.b * S.b ^ j := (Commute.refl S.b).zpow_left j
        have h6 : S.b ^ j * S.b⁻¹ = S.b⁻¹ * S.b ^ j := ((Commute.refl S.b).zpow_left j).inv_right
        rw [hD, hD, map_sub, map_add, map_smul]
        change (S.b ^ j * S.b) S.v + (S.b ^ j * S.b⁻¹) S.v - _ = _
        rw [h5, h6]
        rfl
      rw [sum_b_zpow, map_zero, h4] at h3
      exact h3
    -- and `D` is invertible, so this image is the whole orthogonal complement of the axis in the first block
    have h3 : (shifts S.b S.v).map D = shifts S.b S.v := by
      have hinj : Function.Injective D := (injective_iff_map_eq_zero D).2 fun w hw => hS w (sub_eq_zero.1 hw)
      refine Submodule.eq_of_le_of_finrank_eq ?_ (Submodule.equivMapOfInjective D hinj _).finrank_eq.symm
      rintro _ ⟨w, hw, rfl⟩
      exact sub_mem (add_mem (apply_mem_shifts hw) (symm_apply_mem_shifts hw)) (Submodule.smul_mem _ _ hw)
    have h4 : ∀ w ∈ shifts S.b S.v, join w 0 ∈ F := fun w hw => h2 (h3.symm ▸ hw)
    -- hence the span contains `v`, `v'` and all images of `v'`
    have h5 : join 0 S'.v ∈ F := by
      have h6 := sub_mem hv (h4 _ (self_mem_shifts _ _))
      rwa [← join_sub, sub_self, sub_zero] at h6
    have h6 : shifts S'.b S'.v ≤ F.comap (inrMap ι κ) := by
      rw [shifts, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have h7 := zpow_apply_mem_shifts h5 j
      rw [sum_b_zpow, map_zero] at h7
      exact h7
    have h7 := add_mem (h4 y (h.span hy)) (h6 (h'.span hz))
    change join y 0 + join 0 z ∈ F at h7
    rwa [← join_add, add_zero, zero_add] at h7
  · rw [sum_z₀, Ne, sum_b_eq]
    exact fun h1 => h.z₀_ne h1.1
  · rw [sum_z₁, Ne, sum_b_eq]
    exact fun h1 => h.z₁_ne h1.1
  · rw [sum_z₂, Ne, sum_b_eq]
    exact fun h1 => h.z₂_ne h1.1
  · refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [sum_z₀, sum_z₁, norm_join, norm_join]
    exact add_lt_add (pow_lt_pow_left₀ h.lt₁ (norm_nonneg _) two_ne_zero)
      (pow_lt_pow_left₀ h'.lt₁ (norm_nonneg _) two_ne_zero)
  · refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [sum_z₁, sum_z₂, norm_join, norm_join]
    exact add_lt_add (pow_lt_pow_left₀ h.lt₂ (norm_nonneg _) two_ne_zero)
      (pow_lt_pow_left₀ h'.lt₂ (norm_nonneg _) two_ne_zero)
  · intro k
    obtain ⟨f, hf⟩ := h.square k
    obtain ⟨f', hf'⟩ := h'.square k
    refine ⟨sumHom ι κ (f, f'), ?_⟩
    rw [← _root_.map_mul]
    change sumHom ι κ (S.rot (of k), S'.rot (of k)) = _
    rw [hf, hf']
    rfl

theorem RatPart.sum (h : S.RatPart) (h' : S'.RatPart) : (S.sum S').RatPart := by
  have hj : ∀ x ∈ ratPoints ι, ∀ y ∈ ratPoints κ, join x y ∈ ratPoints (ι ⊕ κ) := by
    intro x hx y hy i
    rcases i with i | i
    · exact hx i
    · exact hy i
  refine ⟨fun g x hx => ?_, hj _ h.e₁_mem _ h'.e₁_mem, hj _ h.e₂_mem _ h'.e₂_mem⟩
  exact hj _ (h.rot_mem g _ fun i => hx (Sum.inl i)) _ (h'.rot_mem g _ fun i => hx (Sum.inr i))

section Reindex

/-- Other names for the coordinates. -/
noncomputable def reindex (S : RotationData (EuclideanSpace ℝ ι)) (e : ι ≃ κ) : RotationData (EuclideanSpace ℝ κ) where
  rot :=
    { toFun := fun g => (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm.trans
        ((S.rot g).trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e))
      map_one' := by
        ext x
        simp
      map_mul' := fun g g' => LinearIsometryEquiv.ext fun x => by
        change LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e (S.rot (g * g') ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm x)) =
          LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e (S.rot g ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm
            (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e (S.rot g' ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm x)))))
        rw [LinearIsometryEquiv.symm_apply_apply, rot_mul_apply] }
  e₁ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e S.e₁
  e₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e S.e₂

variable (e : ι ≃ κ)

theorem reindex_rot (g : FreeGroup Bool) (x : EuclideanSpace ℝ ι) :
    (S.reindex e).rot g (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e x) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e (S.rot g x) := by
  change LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e (S.rot g ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e x))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem reindex_τ_symm (x : EuclideanSpace ℝ ι) :
    (S.reindex e).τ.symm (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e x) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e (S.τ.symm x) := by
  rw [LinearIsometryEquiv.symm_apply_eq]
  change _ = (S.reindex e).rot (of false) _
  rw [reindex_rot]
  change _ = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e (S.τ (S.τ.symm x))
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem reindex_v : (S.reindex e).v = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e S.v := by
  rw [v, v, map_sub]
  congr 1
  exact reindex_rot e _ _

theorem reindex_b (x : EuclideanSpace ℝ ι) : (S.reindex e).b (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e x) =
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e (S.b x) := reindex_rot e _ _

theorem reindex_b_eq {x : EuclideanSpace ℝ ι} : (S.reindex e).b (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e x) =
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e x ↔ S.b x = x := by
  rw [reindex_b, (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).injective.eq_iff]

theorem reindex_z₀ : (S.reindex e).z₀ = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e S.z₀ := by
  rw [z₀, reindex_v, reindex_τ_symm, z₀, map_neg]

theorem reindex_z₁ : (S.reindex e).z₁ = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e S.z₁ := by
  rw [z₁, reindex_v, reindex_z₀, ← map_sub, reindex_τ_symm, z₁]

theorem reindex_z₂ : (S.reindex e).z₂ = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e S.z₂ := by
  rw [z₂, reindex_v, reindex_z₀, reindex_b, ← map_sub, reindex_τ_symm, z₂]

theorem Strong.reindex (h : S.Strong) : (S.reindex e).Strong := by
  have hx : ∀ x : EuclideanSpace ℝ κ, ∃ y : EuclideanSpace ℝ ι, x = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e y :=
    fun x => ⟨_, ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).apply_symm_apply x).symm⟩
  have hinj := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).injective
  constructor
  · intro x hx0 g g' hg hg'
    obtain ⟨y, rfl⟩ := hx x
    rw [reindex_rot] at hg hg'
    exact h.comm y (fun h1 => hx0 (by rw [h1, map_zero])) g g' (hinj hg) (hinj hg')
  · intro x j hj h1
    obtain ⟨y, rfl⟩ := hx x
    rw [reindex_rot] at h1
    exact (reindex_b_eq e).2 (h.fix y j hj (hinj h1))
  · exact fun h1 => h.e₁_ne ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).map_eq_zero_iff.1 h1)
  · exact (reindex_b_eq e).2 h.fix_e₁
  · exact (reindex_b_eq e).2 h.fix_e₂
  · intro x h1
    obtain ⟨y, rfl⟩ := hx x
    rw [reindex_v, LinearIsometryEquiv.inner_map_map]
    exact h.perp y ((reindex_b_eq e).1 h1)
  · intro x h1
    obtain ⟨y, rfl⟩ := hx x
    have hy : y ∈ (axisOf S.b)ᗮ := mem_axisOf_orthogonal.2 fun z hz => by
      have h2 := mem_axisOf_orthogonal.1 h1 _ ((reindex_b_eq e).2 hz)
      rwa [LinearIsometryEquiv.inner_map_map] at h2
    have h2 : (shifts S.b S.v).map ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).toLinearEquiv : _ →ₗ[ℝ] _) ≤
        shifts (S.reindex e).b (S.reindex e).v := by
      rw [shifts, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      have h3 : ((S.reindex e).b ^ j) (S.reindex e).v = LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e ((S.b ^ j) S.v) := by
        rw [← rot_zpow, reindex_v, reindex_rot, rot_zpow]
      have h4 := zpow_mem_shifts (S.reindex e).b (S.reindex e).v j
      rw [h3] at h4
      exact h4
    exact h2 (Submodule.mem_map_of_mem (h.span hy))
  · rw [reindex_z₀, Ne, reindex_b_eq]
    exact h.z₀_ne
  · rw [reindex_z₁, Ne, reindex_b_eq]
    exact h.z₁_ne
  · rw [reindex_z₂, Ne, reindex_b_eq]
    exact h.z₂_ne
  · rw [reindex_z₀, reindex_z₁, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    exact h.lt₁
  · rw [reindex_z₁, reindex_z₂, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    exact h.lt₂
  · intro k
    obtain ⟨f, hf⟩ := h.square k
    refine ⟨(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm.trans
      (f.trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e)), ?_⟩
    change (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm.trans
      ((S.rot (of k)).trans (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e)) = _
    rw [hf]
    refine LinearIsometryEquiv.ext fun x => ?_
    change LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e (f (f ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm x))) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e (f ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e (f ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm x)))))
    rw [LinearIsometryEquiv.symm_apply_apply]

theorem RatPart.reindex (h : S.RatPart) : (S.reindex e).RatPart := by
  have h1 : ∀ x ∈ ratPoints ι, LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e x ∈ ratPoints κ := by
    intro x hx i
    obtain ⟨q, hq⟩ := hx (e.symm i)
    exact ⟨q, by simpa using hq⟩
  have h2 : ∀ x ∈ ratPoints κ, (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).symm x ∈ ratPoints ι := by
    intro x hx i
    obtain ⟨q, hq⟩ := hx (e i)
    exact ⟨q, by simpa using hq⟩
  exact ⟨fun g x hx => h1 _ (h.rot_mem g _ (h2 x hx)), h1 _ h.e₁_mem, h1 _ h.e₂_mem⟩

end Reindex

end RotationData

end Paper4
