import SparseErrors.Stages
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Section 4.2. Integrating (8) needs invariance only for partial translations
    inside A. There is no assumption of an invariant ambient probability. -/

namespace SparseErrors
open MeasureTheory
open scoped Classical ENNReal

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

/-- Domain of the partial translation by g inside A. -/
def inside (A : Set X) (g : G) : Set X := {x | x ∈ A ∧ g • x ∈ A}

omit [MeasurableSpace X] in
/-- The two domains in the displayed bijection of Section 4.2. -/
theorem inside_bij (A : Set X) (g : G) :
    Set.BijOn (fun x => g • x) (inside A g) (inside A g⁻¹) := by
  refine ⟨?_, (MulAction.injective g).injOn, ?_⟩
  · intro x hx
    exact ⟨hx.2, by simpa using hx.1⟩
  · intro y hy
    exact ⟨g⁻¹ • y, ⟨hy.2, by simpa using hy.1⟩, smul_inv_smul g y⟩

/-- The part of invariance used in Section 4.2. A probability on A is
    viewed as a probability on X of mass one on A, by inclusion. -/
def PartialInvariant (G : Type*) [Group G] [MulAction G X] (A : Set X) (ν : Measure X) : Prop :=
  ∀ g : G, MeasurePreserving (fun x => g • x)
    (ν.restrict (inside A g)) (ν.restrict (inside A g⁻¹))

variable {L : Finset G} {C A : Set X} {h : ℕ} {m : X → X → ℝ}
  {ν : Measure X}

omit [MeasurableSpace X] in
theorem IsTransfer.share_support (t : IsTransfer L C A h m) (l : G) (x : X)
    (hx : ENNReal.ofReal (share L m l x) ≠ 0) : x ∈ inside A l := by
  have hs : m x (l • x) ≠ 0 := by
    intro he
    simp [share, he] at hx
  obtain ⟨hc, ha, _⟩ := t.support _ _ hs
  exact ⟨t.subset hc, ha⟩

variable [MeasurableEq X] [MeasurableConstSMul G X]

/-- The first-move test is a finite intersection of Borel tests. -/
theorem measurable_first (L : Finset G) (l : G) :
    MeasurableSet {x : X | First L (fun k => k • x) l} := by
  have heq : {x : X | First L (fun k => k • x) l} =
      ⋂ k ∈ L, {x : X | k • x = l • x → L.toList.idxOf l ≤ L.toList.idxOf k} := by
    ext x
    simp [First]
  rw [heq]
  refine MeasurableSet.biInter L.countable_toSet (fun k _ => ?_)
  by_cases ht : L.toList.idxOf l ≤ L.toList.idxOf k
  · simp [ht]
  · simp only [ht, imp_false]
    exact (measurableSet_eq_fun (measurable_const_smul k) (measurable_const_smul l)).compl

theorem measurable_share (hm : Measurable (Function.uncurry m)) (L : Finset G) (l : G) :
    Measurable (fun x => ENNReal.ofReal (share L m l x)) :=
  (Measurable.ite (measurable_first L l)
    (hm.comp (measurable_id.prodMk (measurable_const_smul l))) measurable_const).ennreal_ofReal

/-- One term of (8) has the same integral at its sources and its recipients. -/
theorem IsTransfer.share_integral (t : IsTransfer L C A h m)
    (hm : Measurable (Function.uncurry m)) (hi : PartialInvariant G A ν) (l : G) :
    (∫⁻ x, ENNReal.ofReal (share L m l x) ∂ν) =
      ∫⁻ y, ENNReal.ofReal (share L m l (l⁻¹ • y)) ∂ν := by
  have hout : Function.support (fun x => ENNReal.ofReal (share L m l x)) ⊆ inside A l :=
    fun x hx => t.share_support l x hx
  have hin : Function.support (fun y => ENNReal.ofReal (share L m l (l⁻¹ • y))) ⊆ inside A l⁻¹ := by
    intro y hy
    have hz := t.share_support l (l⁻¹ • y) hy
    exact ⟨by simpa using hz.2, hz.1⟩
  rw [← setLIntegral_eq_of_support_subset hout, ← setLIntegral_eq_of_support_subset hin]
  have hmap := (hi l⁻¹).map_eq
  rw [inv_inv] at hmap
  rw [← hmap, lintegral_map (measurable_share hm L l) (measurable_const_smul l⁻¹)]

/-- Section 4.2, the bound ν(C) ≤ 1/h for each measurable transfer,
    in particular the finite-stage error estimate in (4). -/
theorem IsTransfer.measure_le [IsProbabilityMeasure ν] (t : IsTransfer L C A h m)
    (hm : Measurable (Function.uncurry m)) (hc : MeasurableSet C)
    (hi : PartialInvariant G A ν) : ν C ≤ ENNReal.ofReal (1 / (h : ℝ)) := by
  have hout : C.indicator (1 : X → ℝ≥0∞) =
      fun x => ∑ l ∈ L, ENNReal.ofReal (share L m l x) := by
    funext x
    rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ => t.share_nonneg l x), t.outgoing]
    by_cases hx : x ∈ C <;> simp [hx]
  calc
    ν C = ∫⁻ x, C.indicator 1 x ∂ν := (lintegral_indicator_one hc).symm
    _ = ∑ l ∈ L, ∫⁻ x, ENNReal.ofReal (share L m l x) ∂ν := by
      rw [hout, lintegral_finsetSum L (fun l _ => measurable_share hm L l)]
    _ = ∑ l ∈ L, ∫⁻ y, ENNReal.ofReal (share L m l (l⁻¹ • y)) ∂ν :=
      Finset.sum_congr rfl (fun l _ => t.share_integral hm hi l)
    _ = ∫⁻ y, ∑ l ∈ L, ENNReal.ofReal (share L m l (l⁻¹ • y)) ∂ν := by
      symm
      exact lintegral_finsetSum L (fun l _ =>
        (measurable_share hm L l).comp (measurable_const_smul l⁻¹))
    _ ≤ ∫⁻ _ : X, ENNReal.ofReal (1 / (h : ℝ)) ∂ν := by
      apply lintegral_mono
      intro y
      dsimp only
      rw [← ENNReal.ofReal_sum_of_nonneg (fun l _ => t.share_nonneg l (l⁻¹ • y))]
      refine ENNReal.ofReal_le_ofReal ((t.incoming y).trans ?_)
      exact div_le_div_of_nonneg_right (by split <;> simp) (Nat.cast_nonneg _)
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- Arbitrarily strong bounds force a common null set for all probabilities
    invariant on the restriction. -/
theorem measure_zero_of_transfers [IsProbabilityMeasure ν]
    (hc : MeasurableSet C) (hi : PartialInvariant G A ν)
    (transfers : ∀ h : ℕ, 0 < h → ∃ L : Finset G, ∃ m,
      IsTransfer L C A h m ∧ Measurable (Function.uncurry m)) : ν C = 0 := by
  have hz : (ν C).toReal = 0 := by
    by_contra hn
    have hp := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hn)
    obtain ⟨n, hn'⟩ := exists_nat_gt (1 / (ν C).toReal)
    have hpos := (one_div_pos.mpr hp).trans hn'
    obtain ⟨L, m, ht, hm⟩ := transfers n (Nat.cast_pos.mp hpos)
    have hb := (ENNReal.toReal_le_toReal (measure_ne_top ν C) ENNReal.ofReal_ne_top).mpr
      (ht.measure_le hm hc hi)
    rw [ENNReal.toReal_ofReal (one_div_pos.mpr hpos).le] at hb
    exact (not_lt_of_ge hb) ((one_div_lt hpos hp).mpr hn')
  exact ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top ν C)

end SparseErrors
