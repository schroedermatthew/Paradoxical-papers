import Paper1.FreePieces
import Paper4.GoodDirections
import Paper4.RotationRows
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Logic.Equiv.Bool

/-!
# Paper 4: two rotations and the choice of the others (Sections 5.2 and 5.3)

`RotationData` consists of two rotations `b` and `τ` of a Euclidean space and of two points `e₁, e₂` on the axis of `b`.
`RotationData.Good` lists the properties in Lemma 6. The motion of the construction is `x ↦ τ x + λ v` with
`v = e₂ - τ e₁`. It takes the point `λ e₁` of the axis to the point `λ e₂` of the axis.

Theorem `exists_block` is statement (12): the other rotations can be chosen as conjugates of `b` in such a way that no
nontrivial word fixes one of the points `z₀, z₁, z₂`.
-/

namespace Paper4

open FreeGroup
open scoped RealInnerProductSpace

/-- Two rotations and two points. The letter `true` stands for `b`, and `false` stands for `τ`. -/
structure RotationData (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  /-- The action of the free group. -/
  rot : FreeGroup Bool →* (V ≃ₗᵢ[ℝ] V)
  /-- The first point on the axis. -/
  e₁ : V
  /-- The second point on the axis. -/
  e₂ : V

namespace RotationData

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (S : RotationData V)

/-- The rotation `b`. -/
def b : V ≃ₗᵢ[ℝ] V := S.rot (of true)

/-- The rotation `τ`. -/
def τ : V ≃ₗᵢ[ℝ] V := S.rot (of false)

/-- The direction of the translation. -/
def v : V := S.e₂ - S.τ S.e₁

/-- The point `-τ⁻¹ v`. For `λ = 1` it goes to the center. -/
def z₀ : V := -S.τ.symm S.v

/-- The point `τ⁻¹ (z₀ - v)`. For `λ = 1` it goes to `z₀`. -/
def z₁ : V := S.τ.symm (S.z₀ - S.v)

/-- The point `τ⁻¹ (b z₀ - v)`. For `λ = 1` it goes to `b z₀`. -/
def z₂ : V := S.τ.symm (S.b S.z₀ - S.v)

/-- **The properties in Lemma 6.** -/
structure Good : Prop where
  comm : ∀ x : V, x ≠ 0 → ∀ g h, S.rot g x = x → S.rot h x = x → g * h = h * g
  fix : ∀ (x : V) (j : ℤ), j ≠ 0 → S.rot (of true ^ j) x = x → S.b x = x
  e₁_ne : S.e₁ ≠ 0
  fix_e₁ : S.b S.e₁ = S.e₁
  fix_e₂ : S.b S.e₂ = S.e₂
  span : shifts S.b S.v = (axisOf S.b)ᗮ
  z₀_ne : S.b S.z₀ ≠ S.z₀
  z₁_ne : S.b S.z₁ ≠ S.z₁
  z₂_ne : S.b S.z₂ ≠ S.z₂
  norm₁ : ‖S.z₁‖ ≠ ‖S.z₀‖
  norm₂ : ‖S.z₂‖ ≠ ‖S.z₀‖
  norm₃ : ‖S.z₂‖ ≠ ‖S.z₁‖

variable {S}

/-- The vector `v` is orthogonal to the axis of `b`. -/
theorem Good.perp (hS : S.Good) : ∀ y, S.b y = y → ⟪S.v, y⟫ = 0 :=
  mem_axisOf_orthogonal.1 (hS.span ▸ self_mem_shifts S.b S.v)

theorem rot_zpow (j : ℤ) : S.rot (of true ^ j) = S.b ^ j := _root_.map_zpow _ _ _

theorem rot_inv_apply (g : FreeGroup Bool) (x : V) : S.rot g⁻¹ (S.rot g x) = x := by
  rw [_root_.map_inv]
  exact (S.rot g).symm_apply_apply x

theorem rot_mul_apply (g h : FreeGroup Bool) (x : V) : S.rot (g * h) x = S.rot g (S.rot h x) := by
  rw [_root_.map_mul]
  rfl

/-- **Statement (11).** A rotation of the group that is not a power of `b` takes no point of the axis, except for zero,
to a point of the axis. -/
theorem Good.axis_inter (hS : S.Good) {g : FreeGroup Bool} (hg : g ∉ Subgroup.zpowers (of true)) {x : V} (hx : x ≠ 0)
    (h1 : S.b x = x) (h2 : S.b (S.rot g x) = S.rot g x) : False := by
  have h3 : S.rot (g⁻¹ * of true * g⁻¹⁻¹) x = x := by
    rw [inv_inv, rot_mul_apply, rot_mul_apply]
    change S.rot g⁻¹ (S.b (S.rot g x)) = x
    rw [h2, rot_inv_apply]
  have h4 := hS.comm x hx _ _ h1 h3
  have h5 := mem_zpowers_of_commute_conj (a := true) (i := 1) one_ne_zero (g := g⁻¹) (by rw [zpow_one]; exact h4)
  exact hg (by simpa using Subgroup.inv_mem _ h5)

theorem of_false_notMem : (of false : FreeGroup Bool) ∉ Subgroup.zpowers (of true) := by
  rintro ⟨n, hn⟩
  have h1 := congrArg (expSum false) hn
  have h2 : expSum false (of true ^ n) = 1 := by
    rw [_root_.map_zpow]
    simp [expSum]
  change expSum false (of true ^ n) = _ at h1
  rw [h2, expSum_self] at h1
  exact one_ne_zero (Multiplicative.ofAdd.injective h1).symm

/-- Conjugates of nonzero powers of `b` by `τ` are not powers of `b`. -/
theorem conj_notMem {i : ℤ} (hi : i ≠ 0) : of false * of true ^ i * (of false)⁻¹ ∉ Subgroup.zpowers (of true) := by
  rintro ⟨n, hn⟩
  have h1 := congrArg (expSum true) hn
  change expSum true (of true ^ n) = _ at h1
  rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, expSum_zpow, expSum_zpow, mul_right_comm, mul_inv_cancel,
    one_mul] at h1
  have h2 : n = i := Multiplicative.ofAdd.injective h1
  change of true ^ n = _ at hn
  rw [h2] at hn
  exact of_false_notMem (mem_zpowers_of_commute_zpow hi (mul_inv_eq_iff_eq_mul.1 hn.symm))

theorem conj_notMem' {i : ℤ} (hi : i ≠ 0) : (of false)⁻¹ * of true ^ i * of false ∉ Subgroup.zpowers (of true) := by
  rintro ⟨n, hn⟩
  have h1 := congrArg (expSum true) hn
  change expSum true (of true ^ n) = _ at h1
  rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, expSum_zpow, expSum_zpow, mul_right_comm, inv_mul_cancel,
    one_mul] at h1
  have h2 : n = i := Multiplicative.ofAdd.injective h1
  change of true ^ n = _ at hn
  rw [h2] at hn
  refine of_false_notMem (mem_zpowers_of_commute_zpow hi ?_)
  rw [mul_assoc, eq_inv_mul_iff_mul_eq] at hn
  exact hn

end RotationData

section Choice

/-- The conjugates `τ ^ j b τ ^ (-j)` with different numbers `j ≥ 0` are free generators. -/
theorem injective_conjugates {K : Type*} [Finite K] {j : K → ℕ} (hj : Function.Injective j) :
    Function.Injective (FreeGroup.lift fun k => of false ^ j k * of true * (of false ^ j k)⁻¹) := by
  haveI := Fintype.ofFinite K
  obtain ⟨m, hm⟩ : ∃ m, ∀ k, j k < m := by
    obtain ⟨m, hm⟩ := (Set.finite_range j).bddAbove
    exact ⟨m + 1, fun k => Nat.lt_succ_of_le (hm ⟨k, rfl⟩)⟩
  let f : K → Fin m := fun k => ⟨j k, hm k⟩
  have hf : Function.Injective f := fun a b e => hj (congrArg Fin.val e)
  have h1 : (FreeGroup.lift fun k => of false ^ j k * of true * (of false ^ j k)⁻¹) =
      (MulAut.conj (of false : FreeGroup Bool)⁻¹).toMonoidHom.comp ((FreeGroup.map Bool.not).comp
        ((FreeGroup.lift fun i : Fin m => Paper1.conjugate i).comp (FreeGroup.map f))) := by
    refine FreeGroup.ext_hom _ _ fun k => ?_
    have h2 : FreeGroup.map Bool.not (Paper1.conjugate (f k)) =
        of false ^ (j k + 1) * of true * (of false ^ (j k + 1))⁻¹ := by simp [Paper1.conjugate, f]
    have h3 : ((MulAut.conj (of false : FreeGroup Bool)⁻¹).toMonoidHom.comp ((FreeGroup.map Bool.not).comp
        ((FreeGroup.lift fun i : Fin m => Paper1.conjugate i).comp (FreeGroup.map f)))) (of k) =
        MulAut.conj (of false : FreeGroup Bool)⁻¹ (FreeGroup.map Bool.not (Paper1.conjugate (f k))) := by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, FreeGroup.map.of, FreeGroup.lift_apply_of]
      rfl
    rw [FreeGroup.lift_apply_of, h3, h2, MulAut.conj_apply, pow_succ']
    group
  rw [h1]
  exact (MulAut.conj (of false : FreeGroup Bool)⁻¹).injective.comp
    ((FreeGroup.map_injective Bool.not_injective).comp
      ((Paper1.injective_lift_conjugate m).comp (FreeGroup.map_injective hf)))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {S : RotationData V}

/-- Nontrivial commuting elements of a free group have a common nontrivial power. -/
theorem exists_common_power {α : Type*} {H : Subgroup (FreeGroup α)} (hH : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x)
    {g g' : FreeGroup α} (hg : g ∈ H) (hg' : g' ∈ H) (h1 : g ≠ 1) (h1' : g' ≠ 1) :
    ∃ p q : ℤ, g ^ p = g' ^ q ∧ g ^ p ≠ 1 := by
  haveI := isCyclic_of_commute hH
  obtain ⟨⟨h, hh⟩, hgen⟩ := IsCyclic.exists_generator (α := H)
  obtain ⟨p, hp⟩ := Subgroup.mem_zpowers_iff.1 (hgen ⟨g, hg⟩)
  obtain ⟨q, hq⟩ := Subgroup.mem_zpowers_iff.1 (hgen ⟨g', hg'⟩)
  have hp' : h ^ p = g := congrArg Subtype.val hp
  have hq' : h ^ q = g' := congrArg Subtype.val hq
  have hh1 : h ≠ 1 := fun e => h1 (by rw [← hp', e, one_zpow])
  have hp0 : p ≠ 0 := fun e => h1 (by rw [← hp', e, zpow_zero])
  have hq0 : q ≠ 0 := fun e => h1' (by rw [← hq', e, zpow_zero])
  refine ⟨q, p, ?_, ?_⟩
  · rw [← hp', ← hq', ← zpow_mul, ← zpow_mul, mul_comm]
  · rw [← hp', ← zpow_mul]
    intro e
    have h2 : h ^ (p * q) = 1 ^ (p * q) := by rw [e, one_zpow]
    exact hh1 (zpow_left_injective (mul_ne_zero hp0 hq0) h2)

/-- **Statement (12).** The free group on `b` and the letters `(j, i)` embeds into the free group on `b` and `τ` in such a way
that `b` goes to `b` and that no nontrivial element fixes one of the three given points outside the axis. -/
theorem RotationData.Good.exists_block (hS : S.Good) (J : Type*) [Finite J] {z : Fin 3 → V}
    (hz : ∀ l, S.b (z l) ≠ z l) :
    ∃ w : Rot J →* FreeGroup Bool, Function.Injective w ∧ w (rotB J) = of true ∧
      ∀ g l, S.rot (w g) (z l) = z l → g = 1 := by
  classical
  let I := J × Fin 3
  haveI : Finite (Option (Fin 4 × I)) := inferInstance
  obtain ⟨n, ⟨ν⟩⟩ := Finite.exists_equiv_fin (Fin 4 × I)
  let j : Option (Fin 4 × I) → ℕ := fun o => match o with
    | none => 0
    | some p => ν p + 1
  have hj : Function.Injective j := by
    rintro (_ | p) (_ | p') e
    · rfl
    · simp [j] at e
    · simp [j] at e
    · have h1 : (ν p : ℕ) = ν p' := by simpa [j] using e
      rw [ν.injective (Fin.ext h1)]
  let W : FreeGroup (Option (Fin 4 × I)) →* FreeGroup Bool :=
    FreeGroup.lift fun k => of false ^ j k * of true * (of false ^ j k)⁻¹
  have hW : Function.Injective W := injective_conjugates hj
  let ε : Fin 4 → Option I → Option (Fin 4 × I) := fun k => Option.map fun p => (k, p)
  have hε : ∀ k, Function.Injective (ε k) := fun k => Option.map_injective fun p p' e => (Prod.ext_iff.1 e).2
  let π : Fin 4 → FreeGroup (Option (Fin 4 × I)) →* FreeGroup (Option (Fin 4 × I)) := fun k =>
    FreeGroup.lift fun o => match o with
      | none => of none
      | some p => if p.1 = k then of (some p) else 1
  have hπ1 : ∀ k x, π k (FreeGroup.map (ε k) x) = FreeGroup.map (ε k) x := by
    intro k x
    have : (π k).comp (FreeGroup.map (ε k)) = FreeGroup.map (ε k) := by
      refine FreeGroup.ext_hom _ _ fun o => ?_
      rcases o with _ | p <;> simp [π, ε]
    exact DFunLike.congr_fun this x
  have hπ2 : ∀ k k', k' ≠ k → ∀ x, π k (FreeGroup.map (ε k') x) ∈ Subgroup.zpowers (of none) := by
    intro k k' hk x
    have : (π k).comp (FreeGroup.map (ε k')) = FreeGroup.lift fun o => match o with
        | none => of none
        | some _ => 1 := by
      refine FreeGroup.ext_hom _ _ fun o => ?_
      rcases o with _ | p <;> simp [π, ε, hk]
    have h1 := DFunLike.congr_fun this x
    rw [MonoidHom.comp_apply] at h1
    rw [h1]
    have h2 : (FreeGroup.lift fun o : Option I => match o with
        | none => (of none : FreeGroup (Option (Fin 4 × I)))
        | some _ => 1).range ≤ Subgroup.zpowers (of none) := by
      rw [FreeGroup.range_lift_eq_closure, Subgroup.closure_le]
      rintro _ ⟨o, rfl⟩
      rcases o with _ | p
      · exact Subgroup.mem_zpowers _
      · exact Subgroup.one_mem _
    exact h2 ⟨x, rfl⟩
  let w : Fin 4 → Rot J →* FreeGroup Bool := fun k => W.comp (FreeGroup.map (ε k))
  have hw : ∀ k, Function.Injective (w k) := fun k => hW.comp (FreeGroup.map_injective (hε k))
  have hwb : ∀ k, w k (rotB J) = of true := fun k => by
    simp [w, W, rotB, ε, j]
  -- each point is bad for at most one of the four groups
  have hbad : ∀ l k k', (∃ g, g ≠ 1 ∧ S.rot (w k g) (z l) = z l) → (∃ g, g ≠ 1 ∧ S.rot (w k' g) (z l) = z l) →
      k = k' := by
    rintro l k k' ⟨g, hg, hgz⟩ ⟨g', hg', hgz'⟩
    by_contra hkk
    have hz0 : z l ≠ 0 := fun e => hz l (by rw [e, _root_.map_zero])
    let H : Subgroup (FreeGroup Bool) :=
      { carrier := {a | S.rot a (z l) = z l}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by
          change S.rot (a * b) (z l) = z l
          rw [RotationData.rot_mul_apply, hb, ha]
        inv_mem' := fun {a} ha => by
          change S.rot a⁻¹ (z l) = z l
          nth_rewrite 1 [← show S.rot a (z l) = z l from ha]
          exact RotationData.rot_inv_apply a _ }
    obtain ⟨p, q, h1, h2⟩ := exists_common_power (H := H) (fun a ha b hb => hS.comm (z l) hz0 a b ha hb)
      (show w k g ∈ H from hgz) (show w k' g' ∈ H from hgz')
      (fun e => hg (hw k (e.trans (_root_.map_one _).symm)))
      (fun e => hg' (hw k' (e.trans (_root_.map_one _).symm)))
    have h3 : FreeGroup.map (ε k) (g ^ p) = FreeGroup.map (ε k') (g' ^ q) := by
      refine hW ?_
      have h4 : w k (g ^ p) = w k' (g' ^ q) := by rw [_root_.map_zpow, _root_.map_zpow, h1]
      exact h4
    have h4 := hπ1 k (g ^ p)
    rw [h3] at h4
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (h4 ▸ hπ2 k k' (fun e => hkk e.symm) (g' ^ q))
    have h5 : w k g ^ p = of true ^ i := by
      rw [h1, ← _root_.map_zpow]
      change W (FreeGroup.map (ε k') (g' ^ q)) = _
      rw [← hi, _root_.map_zpow]
      simp [W, j]
    have hi0 : i ≠ 0 := by
      rintro rfl
      rw [zpow_zero] at h5
      exact h2 h5
    refine hz l (hS.fix (z l) i hi0 ?_)
    rw [← h5]
    exact Subgroup.zpow_mem H hgz p
  -- so one of the four groups is good for all three points
  obtain ⟨k, hk⟩ : ∃ k, ∀ l, ¬ ∃ g, g ≠ 1 ∧ S.rot (w k g) (z l) = z l := by
    by_contra h1
    push Not at h1
    choose f hf using h1
    have h2 : Function.Injective f := fun k k' e => hbad (f k) k k' (hf k) (by rw [e]; exact hf k')
    have h3 := Fintype.card_le_of_injective f h2
    simp at h3
  refine ⟨w k, hw k, hwb k, fun g l hg => ?_⟩
  by_contra h1
  exact hk l ⟨g, h1, hg⟩

end Choice

end Paper4
