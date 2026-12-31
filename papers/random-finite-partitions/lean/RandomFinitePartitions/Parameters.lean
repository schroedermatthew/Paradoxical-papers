import RandomFinitePartitions.Strengthen
import RandomFinitePartitions.RawGraph

/-! # §§2 and 4. Free Borel parameters and pointwise convergence on edges -/

open Set MeasureTheory OccasionalBounds Filter Topology
open scoped Classical unitInterval
noncomputable section
namespace RandomFinitePartitions.Results
variable {X : Type} [MeasurableSpace X] {E : Setoid X}

variable {A : Type} [MeasurableSpace A]

theorem family [StandardBorelSpace X] [StandardBorelSpace A] (B : Geometry E)
    (p : A → Kernel E) (test : Measurable fun z : A × X × X => (p z.1).p z.2.1 z.2.2)
    (r : ℕ) {η : ℝ} (e : 0 < η) :
    ∃ J : Random E (A × I),
      (∀ a x y, y ∈ B.W r x → volume.real {u | (a,u) ∈ J.cut x y} ≤
        phi ((p a).defect x y) + η) ∧
      (∀ a x, ∃ F : Set X, F.Finite ∧ ∀ u y, (J.part (a,u)).r x y → y ∈ F) ∧
      ∀ a x, ∃ n, ∀ u v, (∀ i < n, Coupling.Coins.bit u i = Coupling.Coins.bit v i) →
        ∀ y, (J.part (a,u)).r x y ↔ (J.part (a,v)).r x y := by
  cases isEmpty_or_nonempty A with
  | inl h =>
    let J : Random E (A × I) := {
      part := fun _ => OccasionalBounds.discrete X
      sub := fun ω => isEmptyElim ω.1
      test := (OccasionalBounds.discrete X).test.comp measurable_snd }
    exact ⟨J,fun ω => isEmptyElim ω,fun ω => isEmptyElim ω,fun ω => isEmptyElim ω⟩
  | inr h =>
    let a : Source := { Ω := A, μ := Measure.dirac (Classical.choice h) }
    exact lemma1 B a p test r e

theorem on_edges {B : Geometry E} {R : X → X → Prop} (g : GraphBalls B R)
    (μ : Measure A) [IsProbabilityMeasure μ] (J : ℕ → Random E A) :
    Vanishing μ J ↔ ∀ x y, R x y → Tendsto (fun n => (J n).sep μ x y) atTop (𝓝 0) := by
  refine ⟨fun v x y e => v _ _ (B.sub _ _ _ (g.edge _ _ e)),?_⟩
  intro h
  have same (x) : Tendsto (fun n => (J n).sep μ x x) atTop (𝓝 0) := by
    have no (n) : (J n).cut x x = ∅ := eq_empty_of_forall_notMem fun w k =>
      k (((J n).part w).refl x)
    simp only [Random.sep,no,measureReal_empty]
    exact tendsto_const_nhds
  have all (r x y) (w : y ∈ B.W r x) : Tendsto (fun n => (J n).sep μ x y) atTop (𝓝 0) := by
    induction r generalizing x with
    | zero => rw [B.zero _ _ w]; exact same _
    | succ r ih =>
      obtain ⟨z,k,nz⟩ := g.split r _ _ w
      rcases k with rfl|e
      · exact ih _ nz
      have t := (h _ _ e).add (ih _ nz)
      rw [add_zero] at t
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
        (fun _ => measureReal_nonneg) (fun n => ?_)
      have sub : (J n).cut x y ⊆ (J n).cut x z ∪ (J n).cut z y := by
        intro ω a
        by_cases b : ((J n).part ω).r x z
        · exact .inr fun c => a (((J n).part ω).trans b c)
        exact .inl b
      exact (measureReal_mono sub).trans (measureReal_union_le _ _)
  intro x y e
  obtain ⟨r,w⟩ := (B.large _ _ e).exists
  exact all _ _ _ w

theorem metric_independence [StandardBorelSpace X] (B D : Geometry E) :
    OneBound B ↔ OneBound D :=
  ((theoremC B).2.symm.trans (theoremC D).2)

/-- §4 after Theorem C. The kernel index j is positive. The argument n of
Ready represents the ball of radius n + 1 and tolerance 2^(-(n+1)). -/
theorem uniform_waiting [StandardBorelSpace X] {B : Geometry E} (u : UAmenable B) :
    ∃ (p : ℕ → Kernel E) (f : X → ℕ → ℕ), SequenceWitness p ∧
      (∀ j : ℕ, 0 < j → ∀ x y, y ∈ B.W j x → (p j).defect x y ≤ (1/2 : ℝ)^j) ∧
      Measurable f ∧ ∀ x n, IsLeast {k | Ready B p x n k} (f x n) ∧ f x n ≤ n+1 := by
  choose q hq using fun j : ℕ => u (j+1) (Nat.succ_pos _) (err j) (err_pos j)
  let p (j : ℕ) := q (j-1)
  have bound (j : ℕ) (hj : 0 < j) (x y) (hy : y ∈ B.W j x) :
      (p j).defect x y ≤ (1/2 : ℝ)^j := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact (hq i x y hy).le
  have witness : SequenceWitness p := by
    intro x y e
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num))
      (Eventually.of_forall fun j => (p j).defect_nonneg x y) ?_
    filter_upwards [eventually_ge_atTop 1,B.large x y e] with j hj hy
    exact bound j hj x y hy
  obtain ⟨f,m,least⟩ := waiting B p witness
  refine ⟨p,f,witness,bound,m,fun x n => ⟨least x n,(least x n).2 ?_⟩⟩
  refine ⟨Nat.succ_pos _,fun j hj y hy => ?_⟩
  exact (bound j (by omega) x y (B.mono hj hy)).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj)

end RandomFinitePartitions.Results
