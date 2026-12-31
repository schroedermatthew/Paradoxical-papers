import Paper9.OrbitGPlan
import Paper9.OrbitGMass
import Mathlib.MeasureTheory.Group.Action

/-! Formula (24) and passage to invariance under the whole group. -/

open Set MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Paper9.OrbitG
open Absorb Embed
variable {G X : Type} [Group G] [MetricSpace X] [MeasurableSpace X] [MulAction G X]
  {p : Chain G}


namespace Plan
variable (A : Plan X p)

def P (g : G) := {x | A.union x (g • x)}

variable [ContinuousConstSMul G X] [BorelSpace X]

lemma measurable (g : G) : MeasurableSet (A.P g) := by
  have e : A.P g = ⋃ i, {x | A.T i x (g • x)} := by ext x; simp [P,union]
  rw [e]
  exact MeasurableSet.iUnion fun i => ((A.controlled i).closed.preimage
    (continuous_id.prodMk (continuous_const_smul g))).measurableSet

variable [Countable G] {μ : Measure X}

theorem estimate (h : Invariant A.union μ) (n : ℕ) (g : G)
    (u : Uniform (A.T n) {g} n) :
    n * μ {y | ¬ A.T n y (g • y)} ≤ μ univ := by
  obtain ⟨L⟩ := graphs (A.controlled n)
  have c := A.controlled n
  have fin : ∀ x, {y | A.T n x y}.Finite := by
    obtain ⟨J,_,b⟩ := c.bound
    exact fun x => (J.finite_toSet.image (fun g => g • x)).subset fun y r => b x y r
  have inv : Invariant (A.T n) μ := fun U m f mf fi mv =>
    h U m f mf fi (fun x => ⟨n,mv x⟩)
  have me : MeasurableSet {y | ¬ A.T n y (g • y)} :=
    (c.closed.preimage (continuous_id.prodMk (continuous_const_smul g))).measurableSet.compl
  apply L.bound c.eqv fin inv me
  intro x
  have e : {y | A.T n y x ∧ y ∈ {y | ¬ A.T n y (g • y)}} = bad {y | A.T n x y} g := by
    ext y
    exact ⟨fun k => ⟨c.eqv.symm k.1,fun r => k.2 (c.eqv.trans k.1 r)⟩,
      fun k => ⟨c.eqv.symm k.1,fun r => k.2 (c.eqv.trans k.1 r)⟩⟩
  rw [e]
  exact u x g (Finset.mem_singleton_self _)

theorem conull [IsProbabilityMeasure μ] (h : Invariant A.union μ) (g : G) :
    μ (A.P g)ᶜ = 0 := by
  by_contra ne
  have pos := ENNReal.toReal_pos ne (measure_ne_top μ _)
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt pos
  obtain ⟨n,le,_,un⟩ := A.approx {g} (k+1)
  have sub : (A.P g)ᶜ ⊆ {y | ¬ A.T n y (g • y)} := fun y hy r => hy ⟨n,r⟩
  have bound : ((k+1 : ℕ) : ℝ≥0∞) * μ (A.P g)ᶜ ≤ 1 := by
    exact (mul_le_mul' (Nat.cast_le.mpr le) (measure_mono sub)).trans
      ((A.estimate h n g un).trans_eq measure_univ)
  have le' := ENNReal.toReal_mono ENNReal.one_ne_top bound
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,Nat.cast_add_one,ENNReal.toReal_one,mul_comm] at le'
  exact hk.not_ge ((le_div_iff₀ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos)).mpr le')

theorem invariant [IsProbabilityMeasure μ] (h : Invariant A.union μ) :
    SMulInvariantMeasure G X μ := by
  constructor
  intro g U hu
  let f : X ≃ₜ X := Homeomorph.smul g
  let B := (f ⁻¹' U) ∩ A.P g
  have mb : MeasurableSet B := (hu.preimage f.continuous.measurable).inter (A.measurable g)
  have e : f '' B = U ∩ A.P g⁻¹ := by
    ext y
    constructor
    · rintro ⟨x,⟨hx,r⟩,rfl⟩
      refine ⟨hx,?_⟩
      change A.union (g • x) (g⁻¹ • g • x)
      rw [inv_smul_smul]
      exact A.eqv.symm r
    · rintro ⟨hy,r⟩
      refine ⟨g⁻¹ • y,⟨?_,?_⟩,smul_inv_smul _ _⟩
      · change g • g⁻¹ • y ∈ U; rwa [smul_inv_smul]
      · change A.union (g⁻¹ • y) (g • g⁻¹ • y)
        rw [smul_inv_smul]
        exact A.eqv.symm r
  have equality : μ (f '' B) = μ B := by
    rw [image_eq_range]
    exact h B mb _ (f.continuous.measurable.comp measurable_subtypeVal)
      (f.injective.comp Subtype.val_injective) (fun x => x.2.2)
  rw [e,measure_inter_conull (A.conull h g⁻¹)] at equality
  exact (measure_inter_conull (s := f ⁻¹' U) (A.conull h g)).symm.trans equality.symm

end Plan
end Paper9.OrbitG
