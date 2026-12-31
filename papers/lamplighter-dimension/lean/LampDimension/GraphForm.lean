import LampDimension.Assignment
import Paper1.Involutions

/-! # §2. Lemma 1 from Borel incidence relations alone

Finite-section uniformization from Paper 1 constructs the lists. The
overlap bound forces finite reverse fibers even at unused sites. -/

noncomputable section
open scoped Classical
open Set MeasureTheory
namespace LampDimension.Local
variable {X L : Type} [MeasurableSpace X] [StandardBorelSpace X]

theorem Listed.of_graph {U : X → Finset X}
    (test : Measurable fun z : X × X => z.2 ∈ U z.1) : Listed U := by
  obtain ⟨F,mF,cover,uniq⟩ := Paper1.exists_partial_functions test.setOf
    (fun x => (U x).finite_toSet)
  obtain ⟨a,onto⟩ := exists_surjective_nat (List Bool)
  let e (n : ℕ) := Paper1.swapAlong (F (a n))
  have me (n : ℕ) : Measurable (e n) :=
    Paper1.measurable_swapAlong (mF _) (uniq _)
  refine ⟨e,me,fun n => test.comp (measurable_id.prodMk (me n)),?_⟩
  intro x y h
  have mem : (x,y) ∈ ⋃ i, F i := by rw [cover]; exact h
  obtain ⟨i,hi⟩ := mem_iUnion.mp mem
  obtain ⟨n,rfl⟩ := onto i
  exact ⟨n,Paper1.swapAlong_eq (uniq _) hi⟩

variable [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype L] [Nonempty L]
  (ν : Measure L) [IsProbabilityMeasure ν]

/-- Lemma 1 in graph form. D bounds all indices z whose support meets U x. -/
theorem lemma1_graph (U B : X → Finset X) (A : X → (X → L) → Prop)
    (hU : Measurable fun z : X × X => z.2 ∈ U z.1)
    (hB : Measurable fun z : X × X => z.2 ∈ B z.1)
    (owns : ∀ x, x ∈ B x) (same : ∀ x y, y ∈ B x → B y = B x)
    (loc : ∀ x f g, EqOn f g ↑(U x) → (A x f ↔ A x g))
    (ma : ∀ f, Measurable f → Measurable fun x => A x f)
    {N K : ℕ} (pn : 0 < N) (pk : 0 < K)
    (degree : ∀ x, ∃ D : Finset X, D.card ≤ N ∧
      ∀ y ∈ U x, ∀ z, y ∈ U z → z ∈ D)
    (count : ∀ x, ((U x).image B).card ≤ K)
    (small : ∀ x, prob ν U A x * (4*(N:ℝ))^K < 1) :
    ∃ f : X → L, Measurable f ∧ ∀ x, ¬ A x f := by
  have fin (y : X) : {z | y ∈ U z}.Finite := by
    by_cases h : ∃ x, y ∈ U x
    · obtain ⟨x,hx⟩ := h
      obtain ⟨D,_,sub⟩ := degree x
      exact D.finite_toSet.subset (fun z hz => sub y hx z hz)
    exact (finite_empty.subset fun z hz => (h ⟨z,hz⟩).elim)
  let V (y : X) := (fin y).toFinset
  have rev (x y : X) : y ∈ U x ↔ x ∈ V y := (fin y).mem_toFinset.symm
  have hv : Measurable fun z : X × X => z.2 ∈ V z.1 := by
    simp_rw [← rev]
    exact hU.comp measurable_swap
  apply lemma1 ν U V B A (Listed.of_graph hU) (Listed.of_graph hv)
    (Listed.of_graph hB) rev owns same loc ma pn pk _ count small
  intro x
  obtain ⟨D,hd,sub⟩ := degree x
  apply le_trans (Finset.card_le_card ?_) hd
  intro z hz
  obtain ⟨y,hy,zy⟩ := Finset.mem_biUnion.mp hz
  exact sub y hy z ((rev z y).mpr zy)

#print axioms lemma1_graph
end LampDimension.Local
