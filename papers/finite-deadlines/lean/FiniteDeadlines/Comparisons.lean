import FiniteDeadlines.Scores
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! §1.1. Express the scores in terms of tests on sampled pairs.
This gives Borel measurability, the independent collision formula and monotonicity. -/

namespace FiniteDeadlines.Sample
open Finset
open scoped Classical

variable {G X : Type*} [Group G] [MulAction G X]
variable (μ : Sample G) (R : Setoid X) (x : X)

/-- Taking the maximum over sampled addresses gives the same result. -/
theorem M_le_iff (a : ℝ) :
    μ.M R x ≤ a ↔ ∀ g : μ.support, μ.mass x (cell R (g.val • x)) ≤ a := by
  rw [M, sup'_le_iff]
  constructor
  · exact fun h g => h _ (mem_image.mpr ⟨g.val, g.property, rfl⟩)
  · intro h C hc
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hc
    exact h ⟨g, hg⟩

/-- Equation (2). Conditioning on the first address gives the probability of collision.
The second address is summed with its own weight inside mass. -/
theorem collision : μ.Q R x =
    ∑ g ∈ μ.support, μ.weight g * μ.mass x (cell R (g • x)) := by
  calc
    μ.Q R x = ∑ C ∈ μ.cells R x, ∑ g ∈ μ.support,
        (if g • x ∈ C then μ.weight g else 0) * μ.mass x C := by
      simp only [Q, ← sum_mul, sq, mass]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun g hg => ?_
      have hc : cell R (g • x) ∈ μ.cells R x := mem_image.mpr ⟨g, hg, rfl⟩
      rw [sum_eq_single_of_mem (cell R (g • x)) hc]
      · rw [ite_eq_left (show g • x ∈ cell R (g • x) from R.refl _)]
      · intro C hC ne
        obtain ⟨a, _, rfl⟩ := mem_image.mp hC
        have hn : g • x ∉ cell R (a • x) := fun e => ne (cell_eq (R := R) e)
        rw [ite_eq_right hn, zero_mul]

theorem mass_mono {C D : Set X} (sub : C ⊆ D) : μ.mass x C ≤ μ.mass x D := by
  apply sum_le_sum
  intro g hg
  by_cases h : g • x ∈ C
  · simp [h, sub h]
  · rw [ite_eq_right h]
    split
    · exact (μ.pos g hg).le
    · exact le_rfl

/-- Both scores increase weakly under coarsening. -/
theorem coarsen (S : Setoid X) (h : ∀ ⦃y z⦄, R y z → S y z) :
    μ.M R x ≤ μ.M S x ∧ μ.Q R x ≤ μ.Q S x := by
  have sub (y : X) : cell R y ⊆ cell S y := fun _ e => h e
  constructor
  · exact (μ.M_le_iff R x _).mpr fun g =>
      (μ.mass_mono x (sub _)).trans ((μ.M_le_iff S x _).mp le_rfl g)
  · rw [μ.collision R x, μ.collision S x]
    exact sum_le_sum fun g hg =>
      mul_le_mul_of_nonneg_left (μ.mass_mono x (sub _)) (μ.pos g hg).le

variable [MeasurableSpace X] [MeasurableConstSMul G X]

/-- A Borel equivalence relation gives Borel scores even if its full cells are infinite. -/
theorem measurable_scores (h : Measurable fun p : X × X => R p.1 p.2) :
    Measurable (μ.M R) ∧ Measurable (μ.Q R) := by
  have hm (g : G) : Measurable fun y : X => μ.mass y (cell R (g • y)) := by
    unfold mass
    apply Finset.measurable_sum
    intro a _
    exact Measurable.ite
      ((h.comp ((measurable_const_smul g).prodMk (measurable_const_smul a))).setOf)
      measurable_const measurable_const
  constructor
  · apply measurable_of_Iic
    intro r
    change MeasurableSet {y | μ.M R y ≤ r}
    simp_rw [μ.M_le_iff]
    exact (Measurable.forall fun g : μ.support => (hm g).le' measurable_const).setOf
  · have eq : μ.Q R = fun y =>
        ∑ g ∈ μ.support, μ.weight g * μ.mass y (cell R (g • y)) := funext (μ.collision R)
    rw [eq]
    exact Finset.measurable_sum _ fun g _ => measurable_const.mul (hm g)

end FiniteDeadlines.Sample
