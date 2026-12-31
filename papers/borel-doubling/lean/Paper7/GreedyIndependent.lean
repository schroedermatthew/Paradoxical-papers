import Paper7.GreedyStages

/-! # Paper 7, §4.2. A Borel maximal independent set

As for the coloring, the neighbor lists may include duplicates and the
point itself. Only other points count as neighbors.
-/

noncomputable section
open Set Function Classical
namespace Paper7.Greedy

variable {X I : Type} [MeasurableSpace X] [StandardBorelSpace X] [Fintype I]
    (v : I → X → X)

/-- Add every vertex of the current independent stage that has no
previously selected neighbor. Every omitted vertex has a witness. -/
theorem maximal (mv : ∀ i, Measurable (v i)) (sym : ∀ x i, ∃ j, v j (v i x) = x) :
    ∃ S : Set X, MeasurableSet S ∧ (∀ x ∈ S, ∀ i, v i x ≠ x → v i x ∉ S) ∧
      ∀ x ∉ S, ∃ i, v i x ≠ x ∧ v i x ∈ S := by
  obtain ⟨t,mt,sep⟩ := stages v mv
  let step (k : ℕ) (A : Set X) := A ∪ ({x | t x = k} ∩ ⋂ i, v i ⁻¹' Aᶜ)
  let F : ℕ → Set X := Nat.rec (motive := fun _ => Set X) ∅ step
  have eq (k) : F (k+1) = step k (F k) := rfl
  have mono : Monotone F := monotone_nat_of_le_succ fun _ => subset_union_left
  have ms (k) : MeasurableSet (F k) := by
    induction k with
    | zero => exact MeasurableSet.empty
    | succ k ih => exact ih.union ((mt (measurableSet_singleton k)).inter
        (MeasurableSet.iInter fun i => ih.compl.preimage (mv i)))
  have ind (k) : ∀ x ∈ F k, ∀ i, v i x ≠ x → v i x ∉ F k := by
    induction k with
    | zero => exact fun _ h => False.elim h
    | succ k ih =>
      rw [eq]
      intro x hx i hi hy
      rcases hx with a|⟨a,b⟩ <;> rcases hy with c|⟨c,d⟩
      · exact ih x a i hi c
      · obtain ⟨j,hj⟩ := sym x i
        exact (mem_iInter.mp d j) (show v j (v i x) ∈ F k by rw [hj]; exact a)
      · exact (mem_iInter.mp b i) c
      · exact sep x i hi (Eq.trans a (Eq.symm c))
  let S := ⋃ k, F k
  refine ⟨S,MeasurableSet.iUnion ms,?_,?_⟩
  · intro x hx i hi hy
    obtain ⟨k,a⟩ := mem_iUnion.mp hx
    obtain ⟨l,b⟩ := mem_iUnion.mp hy
    exact ind (max k l) _ (mono (le_max_left k l) a) i hi (mono (le_max_right k l) b)
  · intro x hx
    by_contra! h
    apply hx
    apply mem_iUnion.mpr
    refine ⟨t x + 1,.inr ⟨rfl,mem_iInter.mpr fun i hi => ?_⟩⟩
    have a : v i x ∈ S := mem_iUnion.mpr ⟨t x,hi⟩
    exact h i (fun e => hx (e ▸ a)) a

end Paper7.Greedy
