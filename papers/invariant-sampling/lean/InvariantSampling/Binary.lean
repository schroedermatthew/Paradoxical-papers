import InvariantSampling.Sides

/-! Section 6. Eventual equality on sequences in which both bits recur. -/

open Set Filter
namespace InvariantSampling.Binary

abbrev Space := {x : ℕ → Bool // ∀ b : Bool, ∃ᶠ n in atTop, x n = b}

theorem measurable_recurrent :
    MeasurableSet {x : ℕ → Bool | ∀ b : Bool, ∃ᶠ n in atTop, x n = b} := by
  simp only [frequently_atTop, ofPred_forall]
  refine MeasurableSet.iInter fun b => MeasurableSet.iInter fun N => ?_
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun n => ?_
  by_cases h : N ≤ n
  · simpa only [h, true_and] using
      (measurableSet_eq_fun (measurable_pi_apply (X := fun _ : ℕ => Bool) n)
        (measurable_const (a := b)))
  · simp [h]

instance : StandardBorelSpace Space := measurable_recurrent.standardBorel

def E : Setoid Space where
  r x y := ∀ᶠ n in atTop, x.val n = y.val n
  iseqv := ⟨fun _ => .of_forall fun _ => rfl,
    fun h => h.mono fun _ e => e.symm,
    fun h k => (h.and k).mono fun _ e => e.1.trans e.2⟩

end InvariantSampling.Binary
