import SparseErrors.Reverse

/-! # §2. Borel choice giving (5) from one-color finite experiments -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]


namespace Accounting
variable [StandardBorelSpace X] [MeasurableConstSMul G X]

/-- A finite menu of loads, one per new label. At each center the average
is the old load. Choose one minimizing label per block, simultaneously.
A Borel representative makes the choice constant even on a tie. -/
theorem minimize {P : Type} [Fintype P] [Nonempty P] [MeasurableSpace P]
    {S : Finset G} (R : Approximation X S) (p : X → ℝ) (q : P → X → ℝ)
    (good : ∀ i, Good (q i))
    (avg : ∀ x, ∑ i, q i x = (Fintype.card P : ℝ) * p x) :
    ∃ c : X → P, Measurable c ∧ (∀ x y, R.rel x y → c x = c y) ∧
      ∀ x, total R (fun y => q (c y) y) x ≤ total R p x := by
  let ok (i : P) (x : X) := ∀ j, total R (q i) x ≤ total R (q j) x
  have test (i : P) : Measurable (ok i) := Measurable.forall fun j : P =>
    (measurableSet_le (total_good R _ (good i)).meas (total_good R _ (good j)).meas).mem
  have ex (x) : ∃ i, ok i x := by
    obtain ⟨i,_,hi⟩ := Finset.univ.exists_min_image (fun j => total R (q j) x)
      Finset.univ_nonempty
    exact ⟨i,fun j => hi _ (Finset.mem_univ j)⟩
  obtain ⟨f,mf,hf⟩ := Priority.first (fun i _ => i) (fun _ => measurable_const) ok test ex
  obtain ⟨a,ma,ha,stable⟩ := Priority.representatives R
  let c := f ∘ a
  have same (x y) (e : R.rel x y) : c x = c y := congrArg f (stable _ _ e)
  refine ⟨c,mf.comp ma,same,fun x => ?_⟩
  have eq : total R (fun y => q (c y) y) x = total R (q (c x)) x := by
    apply Finset.sum_congr rfl
    intro y hy
    exact congrArg (fun i => q i y) (same _ _ ((mem_block R _ _).mp hy)).symm
  rw [eq]
  have least (j) : total R (q (c x)) x ≤ total R (q j) x := by
    obtain ⟨i,hi,e⟩ := hf (a x)
    rw [total_same R _ _ _ (ha x),total_same R (q j) _ _ (ha x)]
    change total R (q (f (a x))) _ ≤ _
    rw [e]
    exact hi j
  have pos : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left _ pos
  calc
    _ = ∑ _ : P, total R (q (c x)) x := by simp
    _ ≤ ∑ j : P, total R (q j) x := Finset.sum_le_sum fun j _ => least j
    _ = _ := by
      unfold total
      rw [Finset.sum_comm,Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => avg y

end Accounting
end SparseErrors
