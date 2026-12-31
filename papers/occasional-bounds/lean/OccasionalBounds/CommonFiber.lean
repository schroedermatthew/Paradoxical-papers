import OccasionalBounds.Refine

/-! # §2. A binary tree in a common fiber -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace OccasionalBounds.Uniformization

variable {D X : Type} [MetricSpace D] {f : D → X}

structure Tree (f : D → X) where
  C : ℕ → Set D
  closed : ∀ i, IsClosed (C i)
  fork : ∀ i, Fork (C (2*i+1)) (C (2*i+2)) (C i) i
  z : ℕ → ℕ → D
  inside : ∀ n i, i ≤ n → z n i ∈ C i
  common : ∀ n i, f (z n i) = f (z n 0)

section Construction
variable [MeasurableSpace D] [BorelSpace D] [PolishSpace D]
    [MeasurableSpace X] [TopologicalSpace X] [PolishSpace X] [BorelSpace X]

theorem make_tree (hf : Measurable f) (h : ∀ M : Mask f, ∃ z, M.avoids z) :
    Nonempty (Tree f) := by
  let start : Family f := ⟨fun _ => univ,fun _ => isClosed_univ,fun M => by
    obtain ⟨x,hx⟩ := h M
    exact ⟨fun _ => x,fun _ => ⟨mem_univ _,hx,rfl⟩⟩⟩
  let next (j : ℕ) (U : Family f) := (refine_family hf U j).choose
  let A (n : ℕ) := Nat.rec (motive := fun _ => Family f) start next n
  have step (n : ℕ) : (∀ i ≤ 2*n, (A (n+1)).U i = (A n).U i) ∧
      Fork ((A (n+1)).U (2*n+1)) ((A (n+1)).U (2*n+2)) ((A n).U n) n :=
    (refine_family hf (A n) n).choose_spec
  have stable (i j k : ℕ) (b : i ≤ 2*j) (le : j ≤ k) : (A k).U i = (A j).U i := by
    induction k,le using Nat.le_induction with
    | base => rfl
    | succ n h ih => exact ((step n).1 i (by omega)).trans ih
  choose z hz using fun n => (A n).large (Mask.empty f)
  refine ⟨⟨fun i => (A i).U i,fun _ => Family.closed _ _,?_,z,?_,fun n i => (hz n i).2.2⟩⟩
  · intro i
    rw [stable (2*i+1) (i+1) (2*i+1) (by omega) (by omega),
      stable (2*i+2) (i+1) (2*i+2) (by omega) (by omega)]
    exact (step i).2
  · intro n i le
    rw [← stable i i n (by omega) le]
    exact (hz n i).1
end Construction

namespace Tree

def heightBound (n : ℕ) := Nat.rec (motive := fun _ => ℕ) 0 (fun _ k => 2*k+2) n

def Branch (b : ℕ → ℕ) := b 0 = 0 ∧ ∀ n, b (n+1) = 2*b n+1 ∨ b (n+1) = 2*b n+2

theorem bounds {b : ℕ → ℕ} (h : Branch b) (n : ℕ) : n ≤ b n ∧ b n ≤ heightBound n := by
  induction n with
  | zero => rw [h.1]; exact ⟨le_rfl,le_rfl⟩
  | succ n ih =>
    have t := h.2 n
    change _ ∧ _ ≤ 2*heightBound n+2
    omega

variable (T : Tree f)

/-- The same ambient sequence of first coordinates works for every branch. -/
theorem limit [CompleteSpace D] [TopologicalSpace X] (cf : Continuous f) {b : ℕ → ℕ}
    (hb : Branch b) : ∃ x, (∀ n, x ∈ T.C (b n)) ∧
      Tendsto (fun n => f (T.z (heightBound n) 0)) atTop (𝓝 (f x)) := by
  let u (n) := T.z (heightBound n) (b n)
  have dec : Antitone (fun n => T.C (b n)) := by
    apply antitone_nat_of_succ_le
    intro n
    rcases hb.2 n with e|e
    · rw [e]; exact (T.fork _).1
    · rw [e]; exact (T.fork _).2.1
  have mem {k n} (le : k ≤ n) : u n ∈ T.C (b k) :=
    dec le (T.inside _ _ (bounds hb n).2)
  have small (n) : Narrow (T.C (b (n+1))) (size (b n)) := by
    rcases hb.2 n with e|e
    · rw [e]; exact (T.fork _).2.2.2.1
    · rw [e]; exact (T.fork _).2.2.2.2
  have c : CauchySeq u := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε pos
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt pos
    refine ⟨n+1,fun k hk => ?_⟩
    apply lt_of_le_of_lt (small n _ (mem hk) _ (mem le_rfl))
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr (bounds hb n).1) _)) hn
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨x,fun n => (T.closed _).mem_of_tendsto hx
    ((eventually_ge_atTop n).mono fun _ e => mem e),?_⟩
  exact (cf.continuousAt.tendsto.comp hx).congr
    (fun n => T.common (heightBound n) (b n))

/-- Diagonalize against any proposed list in the common fiber. -/
theorem impossible [CompleteSpace D] [TopologicalSpace X] [T2Space X] (cf : Continuous f)
    (cnt : ∀ y, {x | f x = y}.Countable) (A : Tree f) : False := by
  have h : Branch heightBound := ⟨rfl,fun _ => .inr rfl⟩
  obtain ⟨x,_,hx⟩ := A.limit cf h
  obtain ⟨a,ha⟩ := (cnt (f x)).exists_eq_range ⟨x,rfl⟩
  let b : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0
    (fun n i => if a n ∈ A.C (2*i+1) then 2*i+2 else 2*i+1)
  have step (n) : b (n+1) = if a n ∈ A.C (2*b n+1) then 2*b n+2 else 2*b n+1 := rfl
  have hb : Branch b := by
    refine ⟨rfl,fun n => ?_⟩
    rw [step]
    split <;> simp
  obtain ⟨z,hz,lim⟩ := A.limit cf hb
  have mem : z ∈ {d | f d = f x} := tendsto_nhds_unique lim hx
  rw [ha] at mem
  obtain ⟨n,rfl⟩ := mem
  have hit := hz (n+1)
  rw [step] at hit
  split at hit
  · exact disjoint_left.mp (A.fork _).2.2.1 ‹_› hit
  · contradiction

end Tree
end OccasionalBounds.Uniformization
