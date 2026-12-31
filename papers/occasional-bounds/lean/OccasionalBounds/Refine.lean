import OccasionalBounds.Masks
import Mathlib.Tactic.Linarith

/-! # §2. Refinement by disjoint closed sets of small diameter -/

noncomputable section
open Set Metric MeasureTheory
open scoped Classical
namespace OccasionalBounds.Uniformization

variable {D X : Type} [MetricSpace D]

def Narrow (U : Set D) (ε : ℝ) := ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ ε

/-- A countable family of pairs suffices to separate all distinct points. -/
theorem separators [SecondCountableTopology D] [Nonempty D] {ε : ℝ} (e : 0 < ε) :
    ∃ V W : ℕ → Set D,
      (∀ i, IsClosed (V i) ∧ IsClosed (W i) ∧ Disjoint (V i) (W i) ∧
        Narrow (V i) ε ∧ Narrow (W i) ε) ∧
      ∀ a b : D, a ≠ b → ∃ i, a ∈ V i ∧ b ∈ W i := by
  obtain ⟨c,dense⟩ := TopologicalSpace.exists_dense_seq D
  obtain ⟨a,onto⟩ := exists_surjective_nat (ℕ × ℕ × ℕ)
  let r (k : ℕ) := 1 / ((k : ℝ)+1)
  let left (i : ℕ) := closedBall (c (a i).1) (r (a i).2.2)
  let right (i : ℕ) := closedBall (c (a i).2.1) (r (a i).2.2)
  let valid (i : ℕ) := 2*r (a i).2.2 ≤ ε ∧ Disjoint (left i) (right i)
  refine ⟨fun i => if valid i then left i else ∅,fun i => if valid i then right i else ∅,?_,?_⟩
  · intro i
    have n (x : D) (h : 2*r (a i).2.2 ≤ ε) : Narrow (closedBall x (r (a i).2.2)) ε := by
      intro y hy z hz
      have t := dist_triangle_right y z x
      rw [mem_closedBall] at hy hz
      linarith
    by_cases v : valid i
    · simp only [ite_eq_left v]
      exact ⟨isClosed_closedBall,isClosed_closedBall,v.2,n _ v.1,n _ v.1⟩
    · simp [v,Narrow]
  · intro x y ne
    have pos := dist_pos.mpr ne
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt
      (show 0 < min (ε/2) (dist x y/4) by positivity)
    change r k < _ at hk
    obtain ⟨j,hj⟩ := dense.exists_dist_lt x (show 0 < r k by unfold r; positivity)
    obtain ⟨l,hl⟩ := dense.exists_dist_lt y (show 0 < r k by unfold r; positivity)
    obtain ⟨i,hi⟩ := onto (j,l,k)
    have v : valid i := by
      simp only [valid,left,right,hi]
      refine ⟨by linarith [(lt_min_iff.mp hk).1],disjoint_left.mpr ?_⟩
      intro z u v
      rw [mem_closedBall] at u v
      linarith [(lt_min_iff.mp hk).2,dist_triangle_right x z (c j),
        dist_triangle_right y z (c l),dist_triangle_right x y z]
    refine ⟨i,?_,?_⟩
    · simp only [ite_eq_left v,left,hi,mem_closedBall]; exact hj.le
    · simp only [ite_eq_left v,right,hi,mem_closedBall]; exact hl.le

variable [MeasurableSpace D] [BorelSpace D] [PolishSpace D]
    [MeasurableSpace X] [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
    {f : D → X}

structure Family (f : D → X) where
  U : ℕ → Set D
  closed : ∀ i, IsClosed (U i)
  large : Large f U

def size (j : ℕ) : ℝ := 1 / ((j : ℝ)+1)

def Fork (A B : Set D) (C : Set D) (j : ℕ) :=
  A ⊆ C ∧ B ⊆ C ∧ Disjoint A B ∧ Narrow A (size j) ∧ Narrow B (size j)

/-- Place siblings at positions 2j+1 and 2j+2. Earlier entries stay fixed. -/
theorem refine_family (hf : Measurable f) (U : Family f) (j : ℕ) :
    ∃ V : Family f, (∀ i ≤ 2*j, V.U i = U.U i) ∧
      Fork (V.U (2*j+1)) (V.U (2*j+2)) (U.U j) j := by
  obtain ⟨a,_⟩ := U.large (Mask.empty f)
  let : Nonempty D := ⟨a 0⟩
  obtain ⟨V,W,spec,cover⟩ := separators (D := D) (show 0 < size j by unfold size; positivity)
  let U' (i k : ℕ) := if k = 2*j+1 then U.U j ∩ V i else
    if k = 2*j+2 then U.U j ∩ W i else U.U k
  have cl (i k) : IsClosed (U' i k) := by
    unfold U'
    split
    · exact (U.closed _).inter (spec i).1
    split
    · exact (U.closed _).inter (spec i).2.1
    · exact U.closed _
  have big : ∃ i, Large f (U' i) := by
    by_contra h
    have bad (i) : ∃ M : Mask f, ∀ z, ¬Good f (U' i) M z := by
      by_contra! e
      exact h ⟨i,e⟩
    choose M hm using bad
    obtain ⟨R,imp⟩ := Mask.combine M
    obtain ⟨z,w,hz,hw,eq,ne⟩ := Uniformization.split hf
      (fun i => (U.closed i).measurableSet) U.large j R
    obtain ⟨i,hi,gi⟩ := cover _ _ ne
    let v (k : ℕ) := if k = 2*j+1 then z j else if k = 2*j+2 then w j else z k
    have ve : v 0 = z 0 := by simp [v]
    apply hm i v
    intro k
    rw [ve]
    by_cases l : k = 2*j+1
    · simp only [U',v,ite_eq_left l]
      exact ⟨⟨(hz j).1,hi⟩,imp _ _ (hz j).2.1,(hz j).2.2⟩
    by_cases r : k = 2*j+2
    · simp only [U',v,ite_eq_right l,ite_eq_left r]
      exact ⟨⟨(hw j).1,gi⟩,imp _ _ (hw j).2.1,eq.symm.trans (hz j).2.2⟩
    simp only [U',v,ite_eq_right l,ite_eq_right r]
    exact ⟨(hz k).1,imp _ _ (hz k).2.1,(hz k).2.2⟩
  obtain ⟨i,hi⟩ := big
  refine ⟨⟨U' i,cl i,hi⟩,fun k hk => ?_,?_⟩
  · simp only [U',ite_eq_right (show k ≠ 2*j+1 by omega),ite_eq_right (show k ≠ 2*j+2 by omega)]
  · change Fork (U' i _) (U' i _) _ _
    simp only [U',ite_true,ite_eq_right (show 2*j+2 ≠ 2*j+1 by omega)]
    obtain ⟨_,_,dis,l,r⟩ := spec i
    exact ⟨inter_subset_left,inter_subset_left,dis.mono inter_subset_right inter_subset_right,
      fun x hx y hy => l x hx.2 y hy.2,fun x hx y hy => r x hx.2 y hy.2⟩
end OccasionalBounds.Uniformization
