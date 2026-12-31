import FiniteDeadlines.Patches
import FiniteDeadlines.Generic

/-! # §3.3. Transfer the group bound on every patch at successively chosen scales -/
noncomputable section
open Finset Filter
open scoped Classical
namespace FiniteDeadlines
namespace Lattice

variable {m : ℕ} {X : Type*} [MulAction (Grid m) X] [MeasurableSpace X]
  [StandardBorelSpace X] [MeasurableConstSMul (Grid m) X]

/-- Select all group tests before asking for a cover. The common patch
radius and the output diameter depend on the number of rounds. -/
theorem prepare (B : Balls (Grid m)) (r : ℕ) (free : Free (Grid m) X)
    (I : Finset (Vec m)) :
    ∃ l w : ℕ, ∀ U : Vec m → Set X, (∀ i, Chart B l (U i)) →
      ∃ S : Setoid X, (Measurable fun z : X × X => S z.1 z.2) ∧
        (∀ ⦃x y⦄, S x y → B.close w x y) ∧
        ∀ i ∈ I, ∀ x ∈ U i, (cell S '' B.around r x).encard ≤ ↑(m+1) := by
  induction I using Finset.induction_on with
  | empty =>
    let A : Bounded B X := initial B
    exact ⟨0,0,fun _ _ => ⟨A.H,A.test,A.diam,by simp⟩⟩
  | @insert i I _ ih =>
    obtain ⟨l,w,h⟩ := ih
    let k := (r+w+1)+(r+w+1)
    obtain ⟨P,t,a,c⟩ := upper B k (by unfold k;omega)
    refine ⟨max l k,w+((r+w+1)+t+(r+w+1))+w,fun U hu => ?_⟩
    have prev (j) : Chart B l (U j) := by
      obtain ⟨b,f,mf,hf,same⟩ := hu j
      exact ⟨b,f,mf,hf,fun x y e => same x y (Balls.widen (le_max_left _ _) e)⟩
    obtain ⟨R,b,diam,old⟩ := h U prev
    obtain ⟨u,f,mf,hf,same⟩ := hu i
    have placed := place u free P a c (le_max_right _ _) f mf hf same
    obtain ⟨S,s,sub,d,new⟩ := coarsen_at B R b w diam (B.K r) r (Subset.refl _) t placed
    refine ⟨S,s,d,fun j hj x hx => ?_⟩
    rcases mem_insert.mp hj with e|e
    · subst j
      exact new x hx
    refine le_trans (overlap_of_labels S _ (cell R) _ ?_ ?_) (old j e x hx)
    · exact fun y hy => ⟨y,hy,rfl⟩
    exact fun _ _ z _ eq => sub (eq.symm.subset (R.refl z))

theorem borel [TopologicalSpace X] [BorelSpace X] [PolishSpace X] [Nonempty X]
    [ContinuousConstSMul (Grid m) X] (B : Balls (Grid m)) (free : Free (Grid m) X) :
    AsdimB B (Set.univ : Set X) m := by
  refine ⟨MeasurableSet.univ,fun r _ => ?_⟩
  obtain ⟨l,w,h⟩ := prepare B r free (colors m)
  obtain ⟨U,c,cover⟩ := patches B l free
  obtain ⟨R,b,d,over⟩ := h U c
  refine ⟨R.comap Subtype.val,w,b.comp
    ((measurable_subtypeVal.comp measurable_fst).prodMk
      (measurable_subtypeVal.comp measurable_snd)),fun _ _ e => d e,fun x => ?_⟩
  obtain ⟨i,hi,mem⟩ := cover x.val
  refine le_trans (overlap_of_labels _ _ (fun y : (Set.univ : Set X) => cell R y.val) _ ?_ ?_)
    (over i hi x.val mem)
  · exact fun y hy => ⟨y.val,hy,rfl⟩
  exact fun _ _ z _ e => e.symm.subset (R.refl z.val)

end Lattice
end FiniteDeadlines
