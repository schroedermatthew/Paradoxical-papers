import Paper4.CommonMotions
import Paper4.RationalSpheres

/-!
# Paper 4: Lemma 6 as it stands in the text, and free rational rotations with cyclic stabilizers
-/

namespace Paper4

open MulAction FreeGroup Topology
open scoped RealInnerProductSpace

namespace RotationData

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {S : RotationData V}

/-- **Lemma 6 (i).** The rotations `b` and `τ` generate a free group. An element that acts as the identity fixes `e` and `τ e`. So it commutes
with `b` and with `τ b τ⁻¹`, and it is a power of each of them. -/
theorem Good.rot_injective (hS : S.Good) : Function.Injective S.rot := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have hfix : ∀ x, S.rot g x = x := fun x => by rw [hg]; rfl
  have h1 : g * of true = of true * g := hS.comm S.e₁ hS.e₁_ne _ _ (hfix _) hS.fix_e₁
  have h2 : g * (of false * of true * (of false)⁻¹) = of false * of true * (of false)⁻¹ * g := by
    refine hS.comm (S.τ S.e₁) (fun h => hS.e₁_ne (S.τ.map_eq_zero_iff.1 h)) _ _ (hfix _) ?_
    rw [rot_mul_apply, rot_mul_apply]
    have h3 : S.rot (of false)⁻¹ (S.τ S.e₁) = S.e₁ := rot_inv_apply _ _
    rw [h3]
    exact congrArg _ hS.fix_e₁
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 (mem_zpowers_of_commute_zpow (a := true) (i := 1) one_ne_zero (g := g) (by
    rwa [zpow_one]))
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (mem_zpowers_of_commute_zpow (a := true) (i := 1) one_ne_zero
    (g := (of false)⁻¹ * of true ^ i * of false) (by
      rw [zpow_one]
      calc (of false)⁻¹ * of true ^ i * of false * of true =
          (of false)⁻¹ * (of true ^ i * (of false * of true * (of false)⁻¹)) * of false := by group
        _ = (of false)⁻¹ * (of false * of true * (of false)⁻¹ * of true ^ i) * of false := by rw [h2]
        _ = of true * ((of false)⁻¹ * of true ^ i * of false) := by group))
  -- a conjugate of a nonzero power of `b` by `τ` is no power of `b`
  by_cases hi : i = 0
  · rw [hi, zpow_zero]
  · exact absurd ⟨j, hj⟩ (conj_notMem' hi)

end RotationData

/-- The nonzero points. -/
def punctured (n : ℕ) : SubMulAction (ratRotations n) (EuclideanSpace ℝ (Fin n)) where
  carrier := {x | x ≠ 0}
  smul_mem' := fun g _ hx h => hx (g.1.map_eq_zero_iff.1 h)

/-- The nonzero rational points. -/
def ratPunctured (n : ℕ) : SubMulAction (ratRotations n) (EuclideanSpace ℝ (Fin n)) where
  carrier := {x | x ∈ ratPoints (Fin n) ∧ x ≠ 0}
  smul_mem' := fun g {x} hx => ⟨(g.2.2 x).2 hx.1, fun h => hx.2 (g.1.map_eq_zero_iff.1 h)⟩

instance (n : ℕ) : Countable (ratPunctured n) := by
  have h1 : Function.Injective fun x : ratPunctured n => (⟨x.1, x.2.1⟩ : ratPoints (Fin n)) := fun _ _ h =>
    Subtype.ext (Subtype.mk.inj h)
  exact h1.countable

instance (n : ℕ) : ContinuousConstSMul (ratRotations n) (ratPunctured n) :=
  ⟨fun g => (g.1.continuous.comp continuous_subtype_val).subtype_mk _⟩

namespace RotationData

variable {n : ℕ} {S : RotationData (EuclideanSpace ℝ (Fin n))}

/-- The words in the two rotations as elements of `SO_n(ℚ)`. -/
def Rational.toRat (hQ : S.Rational) : FreeGroup Bool →* ratRotations n where
  toFun g := ⟨S.rot g, hQ.det g, fun x => ⟨fun h => by
    have h1 := hQ.rot_symm_mem g h
    rwa [LinearIsometryEquiv.symm_apply_apply] at h1, hQ.rot_mem g x⟩⟩
  map_one' := Subtype.ext (_root_.map_one S.rot)
  map_mul' g h := Subtype.ext (_root_.map_mul S.rot g h)

theorem Rational.toRat_eq (hQ : S.Rational) :
    FreeGroup.lift (fun t : Bool => cond t (hQ.toRat (of true)) (hQ.toRat (of false))) = hQ.toRat := by
  refine FreeGroup.ext_hom _ _ fun t => ?_
  rw [FreeGroup.lift_apply_of]
  cases t <;> rfl

/-- A group of rational rotations that comes from words and fixes a nonzero vector is cyclic. -/
theorem Good.isCyclic (hS : S.Good) (hQ : S.Rational) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    {H : Subgroup (ratRotations n)} (hH : ∀ g ∈ H, g.1 x = x) (hHR : H ≤ hQ.toRat.range) : IsCyclic H := by
  have h1 : IsCyclic (H.comap hQ.toRat) := by
    refine isCyclic_of_commute fun g hg h hh => ?_
    exact hS.comm x hx g h (hH _ hg) (hH _ hh)
  have h2 : (H.comap hQ.toRat).map hQ.toRat = H := Subgroup.map_comap_eq_self hHR
  rw [← h2]
  exact isCyclic_of_surjective _ (hQ.toRat.subgroupMap_surjective (H.comap hQ.toRat))

end RotationData

/-- **Lemma 6 (the rotations).** For every `n ≥ 3` there are rational rotations `b` and `σ` and a rational vector `e` with `b e = e`
and the following properties. Let `E` be the space of all vectors that `b` fixes, and let `v = pr (σ e) - σ e`, where `pr` is the
orthogonal projection onto `E`. The vector `v` is rational.

1. `b` and `σ` freely generate a free group, and in this group the stabilizer of every nonzero vector is cyclic.
2. For `j ≠ 0` the rotation `b ^ j` fixes no vector outside `E`.
3. The vectors `b ^ j v` span the orthogonal complement of `E`.
4. The vectors `z₀ = -σ⁻¹ v`, `z₁ = σ⁻¹ (z₀ - v)` and `z₂ = σ⁻¹ (b z₀ - v)` do not lie in `E`, and their norms increase. -/
theorem lemma6 {n : ℕ} (hn : 3 ≤ n) :
    ∃ (b σ : ratRotations n) (e : EuclideanSpace ℝ (Fin n)) (E : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
      (v z₀ z₁ z₂ : EuclideanSpace ℝ (Fin n)),
      (e ∈ ratPoints (Fin n) ∧ b.1 e = e) ∧ (∀ x, x ∈ E ↔ b.1 x = x) ∧
      (v = E.starProjection (σ.1 e) - σ.1 e ∧ v ∈ ratPoints (Fin n)) ∧
      (z₀ = -σ.1.symm v ∧ z₁ = σ.1.symm (z₀ - v) ∧ z₂ = σ.1.symm (b.1 z₀ - v)) ∧
      (Function.Injective (FreeGroup.lift fun k : Bool => cond k b σ) ∧ ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
        IsCyclic (stabilizer (ratRotations n) x ⊓ (FreeGroup.lift fun k : Bool => cond k b σ).range : Subgroup (ratRotations n))) ∧
      (∀ (j : ℤ) (x : EuclideanSpace ℝ (Fin n)), j ≠ 0 → (b ^ j).1 x = x → x ∈ E) ∧
      Submodule.span ℝ (Set.range fun j : ℤ => (b ^ j).1 v) = Eᗮ ∧
      (z₀ ∉ E ∧ z₁ ∉ E ∧ z₂ ∉ E) ∧ ‖z₀‖ < ‖z₁‖ ∧ ‖z₁‖ < ‖z₂‖ := by
  obtain ⟨S, hSt, hRat⟩ := RotationData.exists_strong hn
  have hS := hSt.good
  have hQ := hSt.rational hRat
  have hpow : ∀ j : ℤ, (hQ.toRat (of true) ^ j).1 = S.b ^ j := fun _ => rfl
  refine ⟨hQ.toRat (of true), hQ.toRat (of false), S.e₁, axisOf S.b, S.v, S.z₀, S.z₁, S.z₂, ⟨hQ.e₁_mem, hS.fix_e₁⟩, fun x => Iff.rfl,
    ⟨?_, hQ.v_mem⟩, ⟨rfl, rfl, rfl⟩, ⟨?_, fun x hx => ?_⟩, fun j x hj hx => ?_, hS.span, ⟨hS.z₀_ne, hS.z₁_ne, hS.z₂_ne⟩, hSt.lt₁,
    hSt.lt₂⟩
  · -- the vector `v` comes from the projection
    change S.v = (axisOf S.b).starProjection (S.τ S.e₁) - S.τ S.e₁
    have h1 : S.τ S.e₁ = S.e₂ - S.v := by rw [RotationData.v, sub_sub_cancel]
    have h2 : (axisOf S.b).starProjection S.v = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff _).2 (mem_axisOf_orthogonal.2 hS.perp)
    have h3 : (axisOf S.b).starProjection S.e₂ = S.e₂ := Submodule.starProjection_eq_self_iff.2 hS.fix_e₂
    rw [h1, map_sub, h2, h3, sub_zero, sub_sub_cancel]
  · rw [hQ.toRat_eq]
    exact fun g h hgh => hS.rot_injective (congrArg Subtype.val hgh)
  · rw [hQ.toRat_eq]
    exact hS.isCyclic hQ hx (fun g hg => mem_stabilizer_iff.1 (Subgroup.mem_inf.1 hg).1) inf_le_right
  · exact hS.fix x j hj (by rwa [hpow, ← RotationData.rot_zpow] at hx)

/-- **Free rational rotations** in any finite number, with cyclic stabilizers of all nonzero real points. -/
theorem exists_free_rotations {n : ℕ} (hn : 3 ≤ n) (I : Type*) [Finite I] :
    ∃ d : I → ratRotations n, IsFreeCyclic d (punctured n) ∧ IsFreeCyclic d (ratPunctured n) := by
  obtain ⟨b, σ, -, -, -, -, -, -, -, -, -, -, ⟨hinj, hcyc⟩, -⟩ := lemma6 hn
  have hfc : IsFreeCyclic (fun t : Bool => cond t b σ) (punctured n) := by
    refine ⟨hinj, fun x => ?_⟩
    rw [SubMulAction.stabilizer_of_subMul]
    exact hcyc x.1 x.2
  obtain ⟨d, hd⟩ := exists_isFreeCyclic hfc I
  refine ⟨d, hd, hd.free, fun x => ?_⟩
  have h1 : stabilizer (ratRotations n) x = stabilizer (ratRotations n) (⟨x.1, x.2.2⟩ : punctured n) := by
    ext g
    rw [mem_stabilizer_iff, mem_stabilizer_iff, Subtype.ext_iff, Subtype.ext_iff]
    rfl
  rw [h1]
  exact hd.cyclic _

end Paper4
