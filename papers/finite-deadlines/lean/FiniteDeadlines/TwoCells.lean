import FiniteDeadlines.Atoms

/-! # §5. If two cells carry all but ε, either score is at least 1/2 - ε -/
noncomputable section
open Finset Filter
open scoped Classical
namespace FiniteDeadlines.Clockwork


variable {X : Type*} [MulAction Z X]

theorem two_cells (μ : Sample Z) (R : Setoid X) (x : X) (label : X → Bool)
    (bad : Finset Z) (glue : ∀ g ∈ μ.support, g ∉ bad → ∀ h ∈ μ.support, h ∉ bad →
      label (g • x) = label (h • x) → R (g • x) (h • x))
    (ε : ℝ) (loss : ∑ i ∈ μ.support.filter (· ∈ bad), μ.weight i ≤ ε) (q : Bool) :
    1/2 - ε ≤ score q μ R x := by
  let good := μ.support.filter (· ∉ bad)
  let T := good.image (· • x)
  let D := T.image (cell R)
  have sub : D ⊆ μ.cells R x := by
    intro C hC
    obtain ⟨_,t,rfl⟩ := mem_image.mp hC
    obtain ⟨g,e,rfl⟩ := mem_image.mp t
    exact mem_image.mpr ⟨g,(mem_filter.mp e).1,rfl⟩
  have card : D.card ≤ 2 := by
    have e := overlap_of_labels R (T : Set X) label Set.univ
      (fun _ _ => Set.mem_univ _) (by
        intro a ha b hb eq
        obtain ⟨g,u,rfl⟩ := mem_image.mp ha
        obtain ⟨h,v,rfl⟩ := mem_image.mp hb
        exact glue g (mem_filter.mp u).1 (mem_filter.mp u).2 h
          (mem_filter.mp v).1 (mem_filter.mp v).2 eq)
    rw [← coe_image,Set.encard_coe_eq_coe_finsetCard,Set.encard_univ] at e
    simpa [D] using e
  have v : 1 - ε ≤ ∑ C ∈ D, μ.mass x C := by
    have eq : ∑ g ∈ good, μ.weight g = 1 - ∑ g ∈ μ.support.filter (· ∈ bad), μ.weight g := by
      rw [eq_sub_iff_add_eq,add_comm,← μ.total]
      exact sum_filter_add_sum_filter_not _ _ _
    apply le_trans (b := ∑ g ∈ good, μ.weight g) (by rw [eq];linarith)
    simp only [Sample.mass]
    rw [sum_comm]
    apply le_trans (b := ∑ g ∈ good, ∑ C ∈ D, if g • x ∈ C then μ.weight g else 0)
    · refine sum_le_sum fun g hg => ?_
      have e : cell R (g • x) ∈ D :=
        mem_image.mpr ⟨_,mem_image.mpr ⟨_,hg,rfl⟩,rfl⟩
      have hc : g • x ∈ cell R (g • x) := R.refl _
      apply le_trans _ (single_le_sum (s := D)
        (f := fun C => if g • x ∈ C then μ.weight g else 0) ?_ e)
      · rw [ite_eq_left hc]
      intro i _
      split; exacts [(μ.pos _ (mem_filter.mp hg).1).le,le_rfl]
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
    intro i hi _
    apply sum_nonneg
    intro c _
    split; exacts [(μ.pos _ hi).le,le_rfl]
  have a := sum_mul_sq_le_sq_mul_sq D (μ.mass x) (fun _ => (1 : ℝ))
  have sq : (∑ C ∈ D, μ.mass x C)^2 ≤ μ.Q R x * 2 := by
    apply le_trans _ (mul_le_mul
      (show ∑ C ∈ D, μ.mass x C ^2 ≤ μ.Q R x from sum_le_sum_of_subset_of_nonneg sub
        fun _ _ _ => sq_nonneg _) (show (D.card:ℝ) ≤ 2 by exact_mod_cast card)
      (by positivity) (by exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    simpa using a
  have bound : 1/2 - ε ≤ μ.Q R x := by
    linarith [sq_nonneg ((∑ C ∈ D, μ.mass x C) - 1)]
  cases q
  · exact bound.trans (μ.score_bounds R x).2
  exact bound

end FiniteDeadlines.Clockwork
