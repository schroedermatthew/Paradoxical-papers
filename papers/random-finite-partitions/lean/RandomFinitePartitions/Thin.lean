import RandomFinitePartitions.Results

/-! # §5. A probability on countable subsets concentrated on every tail -/

open Set MeasureTheory OccasionalBounds Filter
open scoped Classical unitInterval
noncomputable section
namespace RandomFinitePartitions.Example

structure Thin (X : Type) where
  points : Set X
  countable : points.Countable

namespace Thin
variable {X : Type}

def full (S : Set (Thin X)) := ∃ A : Thin X, ∀ B : Thin X, A.points ⊆ B.points → B ∈ S

theorem common {A B : Set (Thin X)} (a : full A) (b : full B) : (A ∩ B).Nonempty := by
  obtain ⟨M,h⟩ := a
  obtain ⟨N,k⟩ := b
  exact ⟨⟨_,M.countable.union N.countable⟩,h _ subset_union_left,k _ subset_union_right⟩

theorem large : full (univ : Set (Thin X)) := ⟨⟨∅,countable_empty⟩,fun _ _ => trivial⟩
theorem small : ¬ full (∅ : Set (Thin X)) := by
  rintro ⟨M,h⟩
  exact h M Subset.rfl

theorem union (A : ℕ → Set (Thin X)) (h : ∀ i, full (A i)ᶜ) : full (⋃ i, A i)ᶜ := by
  choose M g using h
  refine ⟨⟨_,countable_iUnion fun i => (M i).countable⟩,?_⟩
  intro B sub hi
  obtain ⟨i,k⟩ := mem_iUnion.mp hi
  exact g i B ((subset_iUnion (fun i => (M i).points) i).trans sub) k

instance : MeasurableSpace (Thin X) where
  MeasurableSet' S := full S ∨ full Sᶜ
  measurableSet_empty := .inr (by rw [compl_empty]; exact large)
  measurableSet_compl S h := by rw [compl_compl]; exact h.symm
  measurableSet_iUnion A h := by
    by_cases e : ∃ i, full (A i)
    · obtain ⟨i,M,g⟩ := e
      exact .inl ⟨M,fun B s => mem_iUnion.mpr ⟨i,g B s⟩⟩
    exact .inr (union A fun i => (h i).resolve_left fun a => e ⟨i,a⟩)

def law (X : Type) : Measure (Thin X) :=
  Measure.ofMeasurable (fun S _ => if full S then 1 else 0)
    (ite_eq_right small) (by
      intro A h dis
      by_cases e : ∃ i, full (A i)
      · obtain ⟨i,a⟩ := e
        have b : full (⋃ j, A j) := by
          obtain ⟨M,g⟩ := a
          exact ⟨M,fun B s => mem_iUnion.mpr ⟨i,g B s⟩⟩
        rw [ite_eq_left b,tsum_eq_single i,ite_eq_left a]
        intro j ne
        apply ite_eq_right
        intro c
        obtain ⟨x,l,r⟩ := common c a
        exact disjoint_left.mp (dis ne) l r
      have k (i) : ¬ full (A i) := fun a => e ⟨i,a⟩
      have no : ¬ full (⋃ i, A i) := by
        intro s
        obtain ⟨x,l,r⟩ := common s (union A (fun i =>
          (show full (A i) ∨ full (A i)ᶜ from h i).resolve_left (k i)))
        exact r l
      simp [k,no])

theorem value {A : Set (Thin X)} (h : full A) : law X A = 1 := by
  have test : MeasurableSet A := Or.inl h
  rw [law,Measure.ofMeasurable_apply A test,ite_eq_left h]

instance : IsProbabilityMeasure (law X) := ⟨value large⟩

def has (x : X) := {A : Thin X | x ∈ A.points}

theorem includes (x : X) : full (has x) :=
  ⟨⟨{x},countable_singleton _⟩,fun _ h => h (mem_singleton _)⟩

theorem test (x : X) : MeasurableSet (has x) := Or.inl (includes x)

theorem almost (x : X) : ∀ᵐ A ∂(law X), A ∈ has x := by
  rw [ae_iff]
  change law X (has x)ᶜ = 0
  rw [measure_compl (test x) (measure_ne_top _ _),measure_univ,value (includes x),tsub_self]

end Thin
end RandomFinitePartitions.Example
