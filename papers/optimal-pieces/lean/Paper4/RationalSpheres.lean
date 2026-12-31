import Paper4.Lemma6
import Paper4.Combine
import Paper4.Proposition15

/-!
# Paper 4: rational rotations and the rational points of a sphere (Section 12.3)
-/

namespace Paper4

open Metric Topology Set Module FreeGroup
open scoped RealInnerProductSpace

section Action

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Linear isometries act on the space. -/
instance linAction : MulAction (E ≃ₗᵢ[ℝ] E) E where
  smul g x := g x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem lin_smul (g : E ≃ₗᵢ[ℝ] E) (x : E) : g • x = g x := rfl

theorem lin_inv_smul (g : E ≃ₗᵢ[ℝ] E) (x : E) : g⁻¹ • x = g.symm x := rfl

instance : ContinuousConstSMul (E ≃ₗᵢ[ℝ] E) E := ⟨fun g => g.continuous⟩

/-- Linear isometries act on the spheres around zero. -/
instance sphereAction (r : ℝ) : MulAction (E ≃ₗᵢ[ℝ] E) (sphere (0 : E) r) where
  smul g x := ⟨g x, by rw [mem_sphere_zero_iff_norm, g.norm_map]; exact mem_sphere_zero_iff_norm.1 x.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem sphere_smul {r : ℝ} (g : E ≃ₗᵢ[ℝ] E) (x : sphere (0 : E) r) : ((g • x : sphere (0 : E) r) : E) = g x := rfl

instance (r : ℝ) : ContinuousConstSMul (E ≃ₗᵢ[ℝ] E) (sphere (0 : E) r) :=
  ⟨fun g => (g.continuous.comp continuous_subtype_val).subtype_mk _⟩

end Action

/-- The group `SO(n)`. -/
noncomputable def rotations (n : ℕ) : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :=
  (detHom (EuclideanSpace ℝ (Fin n))).ker

theorem mem_rotations {n : ℕ} {g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)} :
    g ∈ rotations n ↔ detOf g = 1 := MonoidHom.mem_ker

/-- The group `SO_n(ℚ)`. -/
def ratRotations (n : ℕ) : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) where
  carrier := {g | detOf g = 1 ∧ ∀ x, g x ∈ ratPoints (Fin n) ↔ x ∈ ratPoints (Fin n)}
  one_mem' := ⟨detOf_one, fun _ => Iff.rfl⟩
  mul_mem' := fun {g h} hg hh => ⟨by rw [detOf_mul, hg.1, hh.1, one_mul], fun x => (hg.2 (h x)).trans (hh.2 x)⟩
  inv_mem' := fun {g} hg => ⟨by
    have h1 := detOf_inv g
    rwa [hg.1, mul_one] at h1, fun x => by
    rw [← hg.2 (g⁻¹ x)]
    change g (g.symm x) ∈ _ ↔ _
    rw [LinearIsometryEquiv.apply_symm_apply]⟩

theorem ratRotations_le (n : ℕ) : ratRotations n ≤ rotations n := fun _ h => mem_rotations.2 h.1

section Reflections

variable {n : ℕ}

/-- The reflection in the hyperplane orthogonal to `u`. -/
noncomputable def mirror (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ℝ ∙ u)ᗮ.reflection

theorem mirror_apply (u x : EuclideanSpace ℝ (Fin n)) : mirror u x = x - (2 * (⟪u, x⟫ / ‖u‖ ^ 2)) • u := by
  rw [mirror, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, neg_sub, two_smul,
    ← add_smul, ← two_mul]
  rfl

theorem mirror_mirror (u x : EuclideanSpace ℝ (Fin n)) : mirror u (mirror u x) = x :=
  Submodule.reflection_reflection _ x

theorem detOf_mirror {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) : detOf (mirror u) = -1 := by
  have h1 : detOf (mirror u) = (-1) ^ finrank ℝ (ℝ ∙ u)ᗮᗮ := Submodule.det_reflection (ℝ ∙ u)ᗮ
  rw [h1, Submodule.orthogonal_orthogonal, finrank_span_singleton hu, pow_one]

theorem mirror_mem {u x : EuclideanSpace ℝ (Fin n)} (hu : u ∈ ratPoints (Fin n)) (hx : x ∈ ratPoints (Fin n)) :
    mirror u x ∈ ratPoints (Fin n) := by
  obtain ⟨p, hp⟩ := ratPoints_inner hu hx
  obtain ⟨q, hq⟩ := ratPoints_norm_sq hu
  rw [mirror_apply, hp, hq]
  have h1 : (2 * ((p : ℝ) / q)) = ((2 * (p / q) : ℚ) : ℝ) := by push_cast; ring
  rw [h1]
  exact ratPoints_sub hx (ratPoints_smul _ hu)

theorem mirror_mem_iff {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ ratPoints (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    mirror u x ∈ ratPoints (Fin n) ↔ x ∈ ratPoints (Fin n) :=
  ⟨fun h => by simpa only [mirror_mirror] using mirror_mem hu h, mirror_mem hu⟩

/-- Rational reflections take a point as close as we like to any other point with the same norm. -/
theorem exists_mirror (hn : 2 ≤ n) {x y : EuclideanSpace ℝ (Fin n)} (h : ‖x‖ = ‖y‖) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : U ∈ 𝓝 y) : ∃ u ∈ ratPoints (Fin n), u ≠ 0 ∧ mirror u x ∈ U := by
  obtain ⟨u₀, hu₀, h0⟩ : ∃ u₀ : EuclideanSpace ℝ (Fin n), u₀ ≠ 0 ∧ mirror u₀ x = y := by
    by_cases hxy : x = y
    · -- a vector orthogonal to `x`
      have h1 : (ℝ ∙ x)ᗮ ≠ ⊥ := by
        intro h1
        have h2 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ x)
        rw [h1, finrank_bot, finrank_euclideanSpace_fin, add_zero] at h2
        have h3 := finrank_span_le_card (R := ℝ) ({x} : Set (EuclideanSpace ℝ (Fin n)))
        simp only [Set.toFinset_singleton, Finset.card_singleton] at h3
        omega
      obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
      refine ⟨u, hu0, ?_⟩
      have h2 : ⟪u, x⟫ = 0 := by
        rw [real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 hu
      rw [mirror_apply, h2, zero_div, mul_zero, zero_smul, sub_zero, hxy]
    · exact ⟨x - y, sub_ne_zero.2 hxy, Submodule.reflection_sub h⟩
  have h1 : ContinuousAt (fun u : EuclideanSpace ℝ (Fin n) => mirror u x) u₀ := by
    have h2 : (fun u : EuclideanSpace ℝ (Fin n) => mirror u x) = fun u => x - (2 * (⟪u, x⟫ / ‖u‖ ^ 2)) • u :=
      funext fun u => mirror_apply u x
    rw [h2]
    have h3 : ‖u₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu₀)
    fun_prop (disch := exact h3)
  have h2 : {u : EuclideanSpace ℝ (Fin n) | u ≠ 0 ∧ mirror u x ∈ U} ∈ 𝓝 u₀ :=
    Filter.inter_mem (isOpen_ne.mem_nhds hu₀) (h1.preimage_mem_nhds (by rwa [h0]))
  obtain ⟨O, hO, hO', hu⟩ := _root_.mem_nhds_iff.1 h2
  obtain ⟨u, hu1, hu2⟩ := exists_ratPoint hO' ⟨u₀, hu⟩
  exact ⟨u, hu2, hO hu1⟩

/-- Rational rotations take a point as close as we like to any other point with the same norm. The rotation is a product of two
reflections, and the first one is arbitrary. -/
theorem exists_ratRotation (hn : 2 ≤ n) {x y : EuclideanSpace ℝ (Fin n)} (h : ‖x‖ = ‖y‖)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : U ∈ 𝓝 y) : ∃ g ∈ ratRotations n, g x ∈ U := by
  obtain ⟨O, hO, hO', hy⟩ := _root_.mem_nhds_iff.1 hU
  obtain ⟨u, hu, hu0⟩ : ∃ u ∈ ratPoints (Fin n), u ≠ 0 := by
    obtain ⟨u, hu, hu'⟩ := exists_ratPoint (isOpen_compl_singleton (x := (0 : EuclideanSpace ℝ (Fin n))))
      ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
    exact ⟨u, hu', hu⟩
  obtain ⟨u', hu', hu0', h2⟩ := exists_mirror hn (x := mirror u x) (y := y) (by rw [LinearIsometryEquiv.norm_map, h]) (hO'.mem_nhds hy)
  refine ⟨mirror u' * mirror u, ⟨?_, fun z => ?_⟩, hO h2⟩
  · rw [detOf_mul, detOf_mirror hu0, detOf_mirror hu0']
    norm_num
  · exact (mirror_mem_iff hu' _).trans (mirror_mem_iff hu z)

end Reflections

/-- The rational points of the sphere of radius `√q`. -/
def ratSphere (n : ℕ) (q : ℝ) : Set (EuclideanSpace ℝ (Fin n)) := {x | x ∈ ratPoints (Fin n) ∧ ‖x‖ ^ 2 = q}

variable {n : ℕ} {q : ℝ}

theorem ratSphere_subset : ratSphere n q ⊆ sphere 0 √q := fun x hx => by
  rw [mem_sphere_zero_iff_norm, ← hx.2, Real.sqrt_sq (norm_nonneg x)]

theorem mem_sphere_sqrt (hq : 0 ≤ q) {x : EuclideanSpace ℝ (Fin n)} : x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) √q ↔ ‖x‖ ^ 2 = q := by
  rw [mem_sphere_zero_iff_norm]
  constructor
  · intro h
    rw [h, Real.sq_sqrt hq]
  · intro h
    rw [← h, Real.sqrt_sq (norm_nonneg x)]

/-- **The rational points are dense in the sphere**, if there is one. -/
theorem sphere_subset_closure (hn : 2 ≤ n) (hX : (ratSphere n q).Nonempty) :
    sphere (0 : EuclideanSpace ℝ (Fin n)) √q ⊆ closure (ratSphere n q) := by
  obtain ⟨v, hv⟩ := hX
  intro y hy
  refine mem_closure_iff_nhds.2 fun U hU => ?_
  have h1 : ‖v‖ = ‖y‖ := by
    rw [mem_sphere_zero_iff_norm.1 hy, mem_sphere_zero_iff_norm.1 (ratSphere_subset hv)]
  obtain ⟨u, hu, -, h2⟩ := exists_mirror hn h1 hU
  exact ⟨_, h2, mirror_mem hu hv.1, by rw [LinearIsometryEquiv.norm_map]; exact hv.2⟩

theorem ratSphere_smul (g : ratRotations n) (x : EuclideanSpace ℝ (Fin n)) : g • x ∈ ratSphere n q ↔ x ∈ ratSphere n q := by
  change g.1 x ∈ ratPoints (Fin n) ∧ ‖g.1 x‖ ^ 2 = q ↔ _
  rw [g.2.2 x, LinearIsometryEquiv.norm_map]
  rfl

end Paper4
