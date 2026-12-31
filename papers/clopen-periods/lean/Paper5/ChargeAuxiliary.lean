import Paper5.ChargeProbability
import Paper5.ChargeTorsion

/-! # Products with the auxiliary space (§4.3) -/

namespace Paper5

open MeasureTheory TopologicalSpace
universe u
variable {Γ : Type u} {X Y R : Type*} [Group Γ] [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction Γ X] [ContinuousConstSMul Γ X] [MulAction Γ Y] [ContinuousConstSMul Γ Y]
  [CommRing R]

omit [ContinuousConstSMul Γ X] in
theorem HasInvariantProbability.push (h : HasInvariantProbability Γ X)
    (p : C(X, Y)) (he : ∀ (g : Γ) x, p (g • x) = g • p x) : HasInvariantProbability Γ Y := by
  let _ := borel X
  let _ := borel Y
  let _ : BorelSpace X := ⟨rfl⟩
  let _ : BorelSpace Y := ⟨rfl⟩
  obtain ⟨m, hm, hi⟩ := h
  have hp := p.continuous.measurable
  refine ⟨m.map p, inferInstance, fun g U hU => ?_⟩
  rw [Measure.map_apply hp ((continuous_const_smul g).measurable hU),
    Measure.map_apply hp hU, ← hi g _ (hp hU)]
  congr 1
  ext x
  simp [he]

noncomputable def Charge.withIntegerFactor [CompactSpace Y] (ν : Charge Γ X R) (μ : Charge Γ Y ℤ) :
    Charge Γ (X × Y) R where
  val := ν.val.comp μ.project
  unit := by
    change ν.val (μ.project (1 : C(X × Y, ℤ))) = 1
    rw [show μ.project (1 : C(X × Y, ℤ)) = 1 by ext x; exact μ.unit, ν.unit]
  inv g f := by
    change ν.val (μ.project (pull g f)) = ν.val (μ.project f)
    rw [μ.project_pull, ν.inv]

/-- Formula (7) with an integer charge on the second factor, evaluated on a rectangle. -/
theorem Charge.withIntegerFactor_product [CompactSpace Y] (ν : Charge Γ X R) (μ : Charge Γ Y ℤ)
    (f : C(X × Y,ℤ)) (u : C(X,ℤ)) (v : C(Y,ℤ)) (h : ∀ x y, f (x,y) = u x * v y) :
    (ν.withIntegerFactor μ).val f = (μ.val v : R) * ν.val u := by
  have eq : μ.project f = μ.val v • u := by
    ext x
    have row : (slices (ClopenCharge.asLocal f) x).toContinuousMap = u x • v := by
      ext y
      change f (x,y) = u x • v y
      simp only [h,zsmul_eq_mul,Int.cast_id]
    change μ.val (slices (ClopenCharge.asLocal f) x).toContinuousMap = μ.val v • u x
    rw [row,map_zsmul]
    simp only [zsmul_eq_mul,Int.cast_id,mul_comm]
  change ν.val (μ.project f) = _
  rw [eq,map_zsmul,zsmul_eq_mul]

theorem cantor_times_compact [Paper1.IsCantor X] [Nonempty Y] [CompactSpace Y]
    [MetrizableSpace Y] [ZeroDimensionalSpace Y] : Paper1.IsCantor (X × Y) where
  nonempty := inferInstance
  compact := inferInstance
  metrizable := inferInstance
  zeroDimensional := inferInstance
  not_isOpen_singleton z hz := by
    apply Paper1.IsCantor.not_isOpen_singleton z.1
    have he : (fun x => (x, z.2)) ⁻¹' ({z} : Set (X × Y)) = {z.1} := by
      ext x
      simp [Prod.ext_iff]
    rw [← he]
    exact hz.preimage (continuous_id.prodMk continuous_const)


/-- The free example may simultaneously exclude invariant Borel probabilities. -/
theorem free_no_probability [Countable Γ] [Infinite Γ] (hΓ : ¬Paper1.IsAmenable Γ)
    (hu : OrdersInvertible Γ R) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : Paper1.IsCantor X)
      (_ : MulAction Γ X) (_ : ContinuousConstSMul Γ X),
      (∀ (g : Γ) (x : X), g • x = x → g = 1) ∧
      Nonempty (Charge Γ X R) ∧ ¬HasInvariantProbability Γ X := by
  obtain ⟨X, _, _, _, _, hf, ⟨ν⟩⟩ := lemma4 hu
  obtain ⟨Y, _, _, _, _, _, _, _, ⟨μ⟩, hn⟩ := proposition6 Γ hΓ
  refine ⟨X × Y, inferInstance, cantor_times_compact, inferInstance, inferInstance,
    fun g x h => hf g x.1 (congrArg Prod.fst h), ⟨ν.withIntegerFactor μ⟩, fun h => ?_⟩
  exact hn (h.push ⟨Prod.snd, continuous_snd⟩ fun _ _ => rfl)

end Paper5

