import SparseErrors.Refresh

/-! # §2. Failure rates when the first n colors have been fixed -/

noncomputable section
namespace SparseErrors
open scoped Classical Pointwise
open Set Filter Topology

variable {G X : Type} [Group G] [MulAction G X] [MeasurableSpace X]


namespace Experiment
open Accounting
variable {P : Type} [Fintype P] {b : ℕ}

def mix (u : X → Fin b) (n : ℕ) (v : X → P) (w : Fin b → P) (z : X) :=
  if (u z).val < n then v z else w (u z)

def update (u : X → Fin b) (n : ℕ) (v l : X → P) (z : X) :=
  if (u z).val = n then l z else v z

def rate (F : X → (X → P) → Prop) (u : X → Fin b) (n : ℕ) (v : X → P) (x : X) :=
  mean fun w => bit (F x (mix u n v w))

omit [MeasurableSpace X] in
theorem rate_nonneg (F : X → (X → P) → Prop) (u : X → Fin b)
    (n : ℕ) (v : X → P) (x : X) : 0 ≤ rate F u n v x :=
  div_nonneg (Finset.sum_nonneg fun _ _ => bit_nonneg _) (Nat.cast_nonneg _)

omit [MeasurableSpace X] in
theorem last [Nonempty P] (F : X → (X → P) → Prop) (u : X → Fin b) (v : X → P) (x : X) :
    rate F u b v x = bit (F x v) := by
  have e (w : Fin b → P) : mix u b v w = v := by
    funext z
    exact ite_eq_left (u z).isLt
  have ne : (Fintype.card (Fin b → P) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [rate,mean,e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ ne

omit [MeasurableSpace X] in
theorem start (F : X → (X → P) → Prop) (u : X → Fin b) (v : X → P) (x : X) :
    rate F u 0 v x = mean (fun w : Fin b → P => bit (F x (w ∘ u))) := by
  have e (w : Fin b → P) : mix u 0 v w = w ∘ u := by
    funext z
    simp [mix]
  simp only [rate,e]

omit [MeasurableSpace X] in
/-- Average over the label proposed for this color. Every sampled value at
the other colors stays fixed. Repetitions at a single site read the same value. -/
theorem average (F : X → (X → P) → Prop) (u : X → Fin b)
    (n : ℕ) (hn : n < b) (v : X → P) (x : X) :
    ∑ p : P, rate F u (n+1) (update u n v (fun _ => p)) x =
      Fintype.card P * rate F u n v x := by
  let j : Fin b := ⟨n,hn⟩
  let put (w : Fin b → P) (p : P) := Function.update w j p
  have read (w p) : put w p j = p := Function.update_self ..
  have undo (w p) : put (put w p) (w j) = w := by
    funext k
    by_cases h : k = j <;> simp [put,h]
  have e (w : Fin b → P) (p) :
      mix u (n+1) (update u n v (fun _ => p)) w = mix u n v (put w p) := by
    funext z
    by_cases h : u z = j
    · simp [mix,update,h,j,put]
    have ne : (u z).val ≠ n := fun a => h (Fin.ext a)
    have iff : (u z).val < n+1 ↔ (u z).val < n := by omega
    simp [mix,update,ne,iff,put,h]
  unfold rate mean
  simp only [e]
  rw [← Finset.sum_div,← mul_div_assoc]
  exact congrArg (· / (Fintype.card (Fin b → P) : ℝ))
    (refresh (fun w => w j) put read undo (fun w => bit (F x (mix u n v w))))

variable [MeasurableSpace P]

omit [Fintype P] in
theorem measurable_update {u : X → Fin b} (mu : Measurable u) (n : ℕ)
    {v l : X → P} (mv : Measurable v) (ml : Measurable l) :
    Measurable (update u n v l) :=
  Measurable.ite (((measurable_of_countable (fun k : Fin b => k.val)).comp mu).eq
    measurable_const).setOf ml mv

theorem rate_good {F : X → (X → P) → Prop}
    (mf : ∀ v : X → P, Measurable v → Measurable fun x => F x v)
    {u : X → Fin b} (mu : Measurable u) (n : ℕ)
    {v : X → P} (mv : Measurable v) : Good (rate F u n v) := by
  have num (w : Fin b → P) : Good (fun x => bit (F x (mix u n v w))) := by
    have m : Measurable (mix u n v w) :=
      Measurable.ite (measurableSet_lt
        ((measurable_of_countable (fun k : Fin b => k.val)).comp mu) measurable_const)
        mv ((measurable_of_countable w).comp mu)
    exact Good.branch (p := fun x => F x (mix u n v w)) (mf _ m).setOf Good.one Good.zero
  have den : Good (fun _ : X => (Fintype.card (Fin b → P) : ℝ)) := by
    simpa using Good.const (X := X) (Fintype.card (Fin b → P) : ℚ)
  exact (Good.sum Finset.univ _ num).div den

end Experiment
end SparseErrors
