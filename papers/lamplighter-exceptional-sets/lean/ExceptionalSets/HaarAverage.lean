import ExceptionalSets.AllLevels
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # §4. The deterministic list estimate averaged against Haar probability -/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace ExceptionalSets
variable {p : ℕ} [hp : Fact p.Prime]
local instance haarMeasurable : MeasurableSpace ℤ_[p] := borel _
local instance haarBorel : BorelSpace ℤ_[p] := ⟨rfl⟩

/-- Normalize on the full compact additive group. -/
def fullCompact (p : ℕ) [Fact p.Prime] : TopologicalSpace.PositiveCompacts ℤ_[p] :=
  ⟨⟨univ,isCompact_univ⟩,by simp⟩

def haarProbability (p : ℕ) [Fact p.Prime] : Measure ℤ_[p] :=
  Measure.addHaarMeasure (fullCompact p)

instance : IsProbabilityMeasure (haarProbability p) :=
  ⟨Measure.addHaarMeasure_self (K₀ := fullCompact p)⟩

instance : Measure.IsAddHaarMeasure (haarProbability p) := by
  unfold haarProbability
  infer_instance

/-- Isometries permute the finite set of residue classes at each level. -/
theorem isometry_hits_ball {v : ℤ_[p] → ℤ_[p]} (met : Isometry v)
    (n : ℕ) (x : ℤ_[p]) : ∃ y, v y ∈ ball n x := by
  let f (i : ZMod (p^n)) := PadicInt.toZModPow n (v i.val)
  have inj : Function.Injective f := by
    intro i j eq
    have m : v i.val ∈ ball n (v j.val) := eq
    have k := (metric_ball met).mp m
    change PadicInt.toZModPow n (i.val : ℤ_[p]) = PadicInt.toZModPow n (j.val : ℤ_[p]) at k
    simpa only [map_natCast,ZMod.natCast_zmod_val] using k
  obtain ⟨i,e⟩ := Finite.surjective_of_injective inj (PadicInt.toZModPow n x)
  exact ⟨i.val,e⟩

theorem isometry_onto {v : ℤ_[p] → ℤ_[p]} (met : Isometry v) :
    Function.Surjective v := by
  have dense : Dense (range v) := by
    apply dense_iff_inter_open.mpr
    rintro U op ⟨x,hx⟩
    obtain ⟨n,k⟩ := ball_basis (op.mem_nhds hx)
    obtain ⟨y,hy⟩ := isometry_hits_ball met n x
    exact ⟨v y,k hy,mem_range_self y⟩
  intro x
  have e := dense x
  rw [(isCompact_range met.continuous).isClosed.closure_eq] at e
  exact e

def cylinders (p : ℕ) [Fact p.Prime] : Set (Set ℤ_[p]) :=
  {U | ∃ n x, U = ball n x}

theorem cylinder_basis (p : ℕ) [Fact p.Prime] :
    TopologicalSpace.IsTopologicalBasis (cylinders p) := by
  apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨n,x,rfl⟩
    exact ball_open n x
  · intro x U hx op
    obtain ⟨n,k⟩ := ball_basis (op.mem_nhds hx)
    exact ⟨ball n x,⟨n,x,rfl⟩,rfl,k⟩

theorem cylinder_pi (p : ℕ) [Fact p.Prime] : IsPiSystem (cylinders p) := by
  rintro _ ⟨n,x,rfl⟩ _ ⟨m,y,rfl⟩ ⟨z,hx,hy⟩
  rw [← same_ball hx,← same_ball hy]
  rcases le_total n m with h|h
  · exact ⟨m,z,inter_eq_right.mpr (fun _ => coarser h)⟩
  · exact ⟨n,z,inter_eq_left.mpr (fun _ => coarser h)⟩

/-- Agreeing with Haar measure on the generating balls suffices. -/
theorem isometry_haar (μ : Measure ℤ_[p]) [IsProbabilityMeasure μ]
    [Measure.IsAddHaarMeasure μ] {v : ℤ_[p] → ℤ_[p]} (met : Isometry v) :
    MeasurePreserving v μ μ := by
  refine ⟨met.continuous.measurable,?_⟩
  have full : univ ∈ cylinders p := by
    refine ⟨0,0,(eq_univ_of_forall ?_).symm⟩
    intro x
    rw [residue,pow_zero]
    exact one_dvd _
  refine Measure.ext_of_generateFrom_of_iUnion (cylinders p) (fun _ => univ)
    (cylinder_basis p).borel_eq_generateFrom (cylinder_pi p)
    (iUnion_const _) (fun _ => full) (fun _ => measure_ne_top _ _) ?_
  rintro _ ⟨n,x,rfl⟩
  obtain ⟨y,rfl⟩ := isometry_onto met x
  have e : v ⁻¹' ball n (v y) = ball n y := by
    ext z
    exact metric_ball met
  have a : (fun z => v y - y + z) ⁻¹' ball n (v y) = ball n y := by
    ext z
    change v y - y + z ∈ ball n (v y) ↔ _
    rw [residue,residue,show v y-y+z-v y = z-y by ring]
  rw [Measure.map_apply met.continuous.measurable (ball_open _ _).measurableSet,e,
    ← a,measure_preimage_add]

variable {T : Pair p} {s k : ℕ} {f : ℤ_[p] → ℤ_[p]} {U : Set ℤ_[p]}

theorem Path.measurable_visits (w : Path T) (hU : MeasurableSet U) :
    Measurable fun x => (visits w x U : ℝ) := by
  have e : (fun x => (visits w x U : ℝ)) =
      fun x => ∑ j ∈ Finset.range (w.len+1), if w.atTime j x ∈ U then (1:ℝ) else 0 := by
    funext x
    rw [Finset.sum_boole]
    rfl
  rw [e]
  exact Finset.measurable_fun_sum _ fun i _ =>
    Measurable.ite (hU.preimage (w.atTime i).continuous.measurable)
      measurable_const measurable_const

/-- The choice of a path depends only on the finite residue. -/
theorem Script.measurable_visits (R : Script T s k f) (hU : MeasurableSet U) :
    Measurable fun x => (visits (R.word x) x U : ℝ) := by
  let F (z : ℤ_[p] × ZMod (p^s)) := (visits (R.word z.2.val) z.1 U : ℝ)
  let π := PadicInt.toZModPow (p := p) s
  have m : Measurable π := measurable_to_countable fun x => (ball_open s x).measurableSet
  have q : Measurable F := measurable_from_prod_countable_left fun i =>
    (R.word i.val).measurable_visits hU
  have e : (fun x => (visits (R.word x) x U : ℝ)) = F ∘ fun x => (x,π x) := by
    funext x
    rw [R.same x ((π x).val : ℤ_[p]) (by simp [π,ball])]
    rfl
  rw [e]
  exact q.comp (measurable_id.prodMk m)

/-- The actual left side is integrable. Its integral is bounded by the
cost of the isometry list times the Haar probability of the target. -/
theorem Script.average (R : Script T s k f) (μ : Measure ℤ_[p]) [IsProbabilityMeasure μ]
    [Measure.IsAddHaarMeasure μ] (hU : MeasurableSet U) :
    Integrable (fun x => (visits (R.word x) x U : ℝ)) μ ∧
    (∫ x, (visits (R.word x) x U : ℝ) ∂μ) ≤ (k:ℝ) * μ.real U := by
  obtain ⟨v,met,count⟩ := R.visits_le
  let F (i : Fin k) := (v i ⁻¹' U).indicator (1 : ℤ_[p] → ℝ)
  have m (i) := hU.preimage (met i).continuous.measurable
  have int (i) : Integrable (F i) μ := (integrable_const (1:ℝ)).indicator (m i)
  have total := integrable_finsetSum Finset.univ (fun i _ => int i)
  have bound (x) : (visits (R.word x) x U : ℝ) ≤ ∑ i, F i x := by
    have e : ∑ i, F i x = ((Finset.univ.filter fun j => v j x ∈ U).card:ℝ) := by
      simp only [F,Set.indicator,mem_preimage,Pi.one_apply,Finset.sum_boole]
    rw [e]
    exact_mod_cast count x U
  have good : Integrable (fun x => (visits (R.word x) x U : ℝ)) μ := by
    apply total.mono' (R.measurable_visits hU).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact bound x
  refine ⟨good,(integral_mono good total bound).trans_eq ?_⟩
  have val (i) : (∫ x, F i x ∂μ) = μ.real U :=
    (integral_indicator_one (m i)).trans
      ((isometry_haar μ (met i)).measureReal_preimage hU.nullMeasurableSet)
  rw [integral_finsetSum Finset.univ (fun i _ => int i)]
  simp only [val,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- Specialize to any of the four chosen words at any level, with
the canonical normalized additive Haar measure. -/
theorem Level.haar_average {β : ℤ_[p]ˣ} {c i : ℕ}
    (L : Level T β c i) (b r : Bool) (hU : MeasurableSet U) :
    (∫ x, (visits ((L.path b r).word x) x U : ℝ) ∂haarProbability p) ≤
      (budget p c i:ℝ) * (haarProbability p).real U :=
  ((L.path b r).average (haarProbability p) hU).2

#print axioms isometry_haar
#print axioms Script.average
#print axioms Level.haar_average
end ExceptionalSets
