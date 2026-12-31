import Paper8.SeriesStep
import Paper8.IndexTransfer

/-! Theorem 7 and Theorem A(e). A well-ordered index type allows
arbitrary countable ordinal lengths, including a limit as the last term. -/

open Finset
namespace Paper8
variable {G Q X : Type} [Group G] [Group Q]

/-- An increasing normal series with a specified successor condition.
At a limit every element already occurs earlier. We also allow a
successor to use any earlier term when the same condition holds. -/
def HasSeries (N : Subgroup G) (P : Subgroup G → Subgroup G → Prop) : Prop :=
  ∃ (ι : Type) (_ : LinearOrder ι) (_ : WellFoundedLT ι) (M : ι → Subgroup G),
    Monotone M ∧ (∀ i, (M i).Normal) ∧ (∀ i, M i ≤ N) ∧ (∃ i, M i = N) ∧
    ∀ i, M i = ⊥ ∨ (∀ g ∈ M i, ∃ j < i, g ∈ M j) ∨ ∃ j < i, P (M j) (M i)

namespace Series

lemma capture {ι : Type} [LinearOrder ι] (M : ι → Subgroup G) (mono : Monotone M)
    (i : ι) (lim : ∀ g ∈ M i, ∃ j < i, g ∈ M j)
    (T : Finset G) (inc : ∀ g ∈ T, g ∈ M i) :
    ∃ j < i, ∀ g ∈ T, g ∈ M j := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨j,hj,_⟩ := lim _ (M i).one_mem
    exact ⟨j,hj,by simp⟩
  | @insert g T _ ih =>
    obtain ⟨j,hj,mem⟩ := ih fun g hg => inc _ (mem_insert_of_mem hg)
    obtain ⟨k,hk,hg⟩ := lim g (inc _ (mem_insert_self _ _))
    refine ⟨max j k,max_lt hj hk,?_⟩
    intro a ha
    rcases mem_insert.mp ha with rfl | he
    · exact mono (le_max_right _ _) hg
    · exact mono (le_max_left _ _) (mem _ he)

theorem through [MetricSpace X] [CompactSpace X] [Nonempty X] [MulAction G X]
    [ContinuousConstSMul G X] (π : G →* Q) (hs : Function.Surjective π)
    (hq : SubgroupTowers Q) (hm : MulAction.IsMinimal G X) (ha : TopologicallyAmenable G X)
    {V : Set X} (hv : IsOpen V) (hne : V.Nonempty)
    {P : Subgroup G → Subgroup G → Prop} (series : HasSeries π.ker P)
    (advance : Advances π.ker P V) : Compares G V := by
  obtain ⟨ι,lo,wf,M,mono,norm,sub,⟨k,hk⟩,steps⟩ := series
  refine finish π hs hq hm ha hv hne ?_
  suffices all : ∀ i, Stage V (M i) by rw [← hk]; exact all k
  intro i
  have hw : WellFounded ((· < ·) : ι → ι → Prop) := wellFounded_lt
  induction i using hw.induction with
  | h i ih =>
    let : (M i).Normal := norm i
    rcases steps i with eq | lim | ⟨j,hj,cond⟩
    · rw [eq]
      exact start G V
    · refine limit π hs hq hm ha hv hne _ (sub i) ?_
      intro T hT
      obtain ⟨j,hj,mem⟩ := capture M mono i lim T hT
      exact ⟨_,norm j,sub j,ih j hj,mem⟩
    · let : (M j).Normal := norm j
      exact advance _ _ (mono hj.le) (sub i) cond (ih j hj)

end Series

theorem theorem7_first [Countable G] [Infinite Q] (π : G →* Q) (hs : Function.Surjective π)
    (ht : ∃ p, 0 < p ∧ Towers Q p) (series : HasSeries π.ker (FirstStep π)) :
    ComparisonProperty G := by
  intro X _ _ _ _ _ _ _ hm ha _ V hv hne
  exact Series.through π hs (subgroup_of_towers ht) hm ha hv hne series
    (Series.first_step π hs ht hm ha hv hne)

theorem theorem7_second (π : G →* Q) (hs : Function.Surjective π)
    (hq : SubgroupTowers Q) (series : HasSeries π.ker RankStep) :
    ComparisonProperty G := by
  intro X _ _ _ _ _ _ _ hm ha _ V hv hne
  exact Series.through π hs hq hm ha hv hne series (Series.rank_step π hs hq hm ha hv hne)

end Paper8
