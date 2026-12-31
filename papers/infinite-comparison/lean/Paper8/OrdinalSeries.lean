import Paper8.SeriesAmbient
import Paper8.ExampleActions

/-! The countable ordinal forms of Theorem 7, and the circle threshold in §10. -/
open Paper8

namespace Paper8.OrdinalSeries

/-- A countable well-order with endpoints, union at limits and the indicated
condition on each consecutive pair gives the more flexible 'HasSeries'. -/
theorem from_printed_series {G I : Type} [Group G] [LinearOrder I]
    [WellFoundedLT I] [OrderBot I] [OrderTop I] [Countable I]
    (N : Subgroup G) (P : Subgroup G → Subgroup G → Prop) (M : I → Subgroup G)
    (mono : Monotone M) (norm : ∀ i, (M i).Normal)
    (start : M ⊥ = ⊥) (finish : M ⊤ = N)
    (lim : ∀ i, i ≠ ⊥ → (∀ j < i, ∃ k, j < k ∧ k < i) →
      ∀ g ∈ M i, ∃ j < i, g ∈ M j)
    (step : ∀ j i, j < i → (¬ ∃ k, j < k ∧ k < i) → P (M j) (M i)) :
    HasSeries N P := by
  refine ⟨I,inferInstance,inferInstance,M,mono,norm,?_,⟨⊤,finish⟩,?_⟩
  · intro i
    rw [← finish]
    exact mono le_top
  · intro i
    by_cases z : i = ⊥
    · exact Or.inl (z ▸ start)
    by_cases l : ∀ j < i, ∃ k, j < k ∧ k < i
    · exact Or.inr (Or.inl (lim i z l))
    rw [not_forall] at l
    obtain ⟨j, h⟩ := l
    rw [not_imp] at h
    exact Or.inr (Or.inr ⟨j,h.1,step j i h.1 h.2⟩)

theorem theorem7_first {G I : Type} {Q : Type} [Group G] [Group Q] [Countable G] [Infinite Q]  [LinearOrder I]
    [WellFoundedLT I] [OrderBot I] [OrderTop I] [Countable I]
    (π : G →* Q) (hs : Function.Surjective π)
    (ht : ∃ p, 0 < p ∧ Towers Q p)
    (M : I → Subgroup G)
    (mono : Monotone M) (norm : ∀ i, (M i).Normal)
    (start : M ⊥ = ⊥) (finish : M ⊤ = π.ker)
    (lim : ∀ i, i ≠ ⊥ → (∀ j < i, ∃ k, j < k ∧ k < i) →
      ∀ g ∈ M i, ∃ j < i, g ∈ M j)
    (step : ∀ j i, j < i → (¬ ∃ k, j < k ∧ k < i) → FirstStep π (M j) (M i)) :
    ComparisonProperty G :=
  Paper8.theorem7_first π hs ht
    (from_printed_series _ _ M mono norm start finish lim step)

theorem theorem7_second {G I : Type} {Q : Type} [Group G] [Group Q]  [LinearOrder I]
    [WellFoundedLT I] [OrderBot I] [OrderTop I] [Countable I]
    (π : G →* Q) (hs : Function.Surjective π)
    (ht : SubgroupTowers Q)
    (M : I → Subgroup G)
    (mono : Monotone M) (norm : ∀ i, (M i).Normal)
    (start : M ⊥ = ⊥) (finish : M ⊤ = π.ker)
    (lim : ∀ i, i ≠ ⊥ → (∀ j < i, ∃ k, j < k ∧ k < i) →
      ∀ g ∈ M i, ∃ j < i, g ∈ M j)
    (step : ∀ j i, j < i → (¬ ∃ k, j < k ∧ k < i) → AmbientStep (M j) (M i)) :
    ComparisonProperty G :=
  Paper8.theoremA_e π hs ht
    (from_printed_series _ _ M mono norm start finish lim step)

-- Empty series of factors, including a false step predicate.
theorem empty_series (G : Type) [Group G] : HasSeries (⊥ : Subgroup G) (fun _ _ => False) := by
  apply from_printed_series _ _ (fun _ : Fin 1 => ⊥) monotone_const
    (fun _ => inferInstance) rfl rfl
  · exact fun i hi => (hi (Subsingleton.elim _ _)).elim
  · exact fun j i h => ((ne_of_lt h) (Subsingleton.elim j i)).elim

open Paper8.Plane

theorem third_arc (t : ℝ) (ht : Irrational t) (c : Rotate.Circle) :
    let _ := Rotate.action Ends.Space Q (t : Rotate.Circle) (MonoidHom.id Q)
    let O := {y : K Q | y.2 1 ∈ Metric.ball c ((1 / 3 : ℝ) / 2)}
    mπ πReg O = 4 ∧ ¬ mπ πReg O ≤ 3 := by
  intro _ O
  have h := (regular_example t ht).2 c (1/3) (by norm_num)
  change mπ πReg O = _ at h
  norm_num at h
  exact ⟨h,by omega⟩

end Paper8.OrdinalSeries
