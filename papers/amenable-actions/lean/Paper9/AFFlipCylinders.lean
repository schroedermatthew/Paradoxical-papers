import Paper9.AFFlipMeasure

/-! In the example of §4.3, finite changes permute the cylinders for each
finite coordinate set transitively. Their Haar masses give the fair bit law. -/

open Set MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace Paper9.AFFlip

/-- Sequences with the prescribed digits on the coordinates in `S`. -/
def cylinder (S : Finset ℕ) (d : ↥S → K) : Set A := {x | ∀ i : ↥S, x i = d i}

lemma cylinder_measurable (S : Finset ℕ) (d : ↥S → K) :
    MeasurableSet (cylinder S d) := by
  have c : cylinder S d = {x : A | (fun i : ↥S => x i) = d} := by
    ext x
    exact funext_iff.symm
  rw [c]
  exact (isClosed_eq (continuous_pi fun i => continuous_apply i.val)
    continuous_const).measurableSet

theorem cylinder_translate (S : Finset ℕ) (d e : ↥S → K) :
    ∃ t : A, Thin t ∧ (fun x => t * x) ⁻¹' cylinder S e = cylinder S d := by
  let t : A := fun i => if h : i ∈ S then e ⟨i,h⟩ * (d ⟨i,h⟩)⁻¹ else 1
  refine ⟨t, S.finite_toSet.subset ?_, ?_⟩
  · intro i hi
    by_contra h
    exact hi (dite_eq_right h)
  ext x
  change (∀ i : ↥S, t i * x i = e i) ↔ ∀ i : ↥S, x i = d i
  apply forall_congr'
  intro i
  have h : t i * d i = e i := by simp [t, i.property]
  exact (iff_of_eq (congrArg (t i * x i = ·) h.symm)).trans (mul_right_inj _)

theorem cylinder_equal_mass (S : Finset ℕ) (d e : ↥S → K) :
    prob (cylinder S d) = prob (cylinder S e) := by
  obtain ⟨t, _, ht⟩ := cylinder_translate S d e
  rw [← ht]
  exact (measurePreserving_mul_left prob t).measure_preimage
    (cylinder_measurable S e).nullMeasurableSet

theorem cylinder_mass (S : Finset ℕ) (d : ↥S → K) :
    prob (cylinder S d) = 1 / 2 ^ S.card := by
  have cover : (⋃ e, cylinder S e) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr ⟨fun i => x i, fun _ => rfl⟩
  have disj : Pairwise (Function.onFun Disjoint (cylinder S)) := by
    intro e f h
    exact disjoint_left.mpr fun _ he hf => h (funext fun i => (he i).symm.trans (hf i))
  have total := measure_iUnion (μ := prob) disj (cylinder_measurable S)
  rw [cover, measure_univ, tsum_fintype,
    Finset.sum_congr rfl (fun e _ => cylinder_equal_mass S e d),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun] at total
  have two : Fintype.card K = 2 := by
    unfold K
    rw [Fintype.card_multiplicative, ZMod.card]
  rw [two, Fintype.card_coe, Nat.cast_pow, Nat.cast_ofNat] at total
  exact (ENNReal.eq_div_iff (pow_ne_zero _ (by simp))
    (ENNReal.pow_ne_top (by simp))).mpr total.symm

end Paper9.AFFlip
