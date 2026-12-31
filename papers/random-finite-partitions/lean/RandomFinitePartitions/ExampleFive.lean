import RandomFinitePartitions.Weak
import RandomFinitePartitions.Roots
import RandomFinitePartitions.Inward

/-! # §5. Example 5 and the obstruction to pointwise amenability -/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical unitInterval
noncomputable section
namespace RandomFinitePartitions.Example

open Paper10

open Fixed Topology

theorem nonamenable : ¬ Amenable E := by
  intro h
  obtain ⟨a,J,k⟩ := (Results.proposition4 B).mp h
  have van (s : Γ) (hs : s ∈ S) : Tendsto (fun n => loss a (J n) s) atTop (𝓝 0) := by
    let f (n : ℕ) (x : V) := (J n).sep a.μ x (s • x)
    have m (n : ℕ) : Measurable (f n) := by
      let U := {z : V × a.Ω | z.2 ∈ (J n).cut z.1 (s • z.1)}
      have test : MeasurableSet U := ((J n).test.comp (measurable_snd.prodMk
        (measurable_fst.prodMk ((mp s).measurable.comp measurable_fst)))).not.setOf
      exact (measurable_measure_prodMk_left test).ennreal_toReal
    have b (n : ℕ) : ∀ᵐ x ∂μ, ‖f n x‖ ≤ 1 := Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (show 0 ≤ f n x from measureReal_nonneg)]
      exact (measureReal_mono (subset_univ _)).trans probReal_univ.le
    have conv : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0) :=
      Eventually.of_forall fun x => k x _ ⟨1,Adjacency.edge (edge.mpr ⟨s,hs,rfl⟩)⟩
    simp_rw [loss_formula]
    simpa using tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun n => (m n).aestronglyMeasurable) (integrable_const _) b conv
  have t : Tendsto (fun n => ∑ s ∈ S, loss a (J n) s) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum S van
  obtain ⟨n,b⟩ := (t.eventually (gt_mem_nhds (show (0:ℝ) < 2 by norm_num))).exists
  exact (average_lower a (J n)).not_gt b

theorem example5 :
    (actionGraph S V).IsAcyclic ∧ (∀ x, {y | R x y}.ncard = 4) ∧
    (∀ n : ℕ, sSup (values (LocalParts B 1 (2^(n+1)))) ≤ 1 / 2^n ∧
      1/2 ≤ opt (GlobalParts B 1 (2^(n+1)))) ∧
    ∃ J : ℕ → Rooted.Ω V → OccasionalBounds.Part V,
      (∀ n x y, Measurable fun s => (J n s).r x y) ∧
      (∀ n m, n ≤ m → ∀ s x y, (J n s).r x y → (J m s).r x y) ∧
      (∀ n s x y, (J n s).r x y → y ∈ B.W (2^(n+1)) x) ∧
      ∀ n x y, R x y → (Rooted.law V).real {s | ¬ (J n s).r x y} = 1/2^n :=
  ⟨forest,degree,fun n => ⟨rooting.some.finite_upper graph.balls n,lower _⟩,
    rooting.some.weak graph.balls⟩

#print axioms example5
#print axioms nonamenable

end RandomFinitePartitions.Example
