import InvariantSampling.BinaryRows
import InvariantSampling.BinaryDelays
import InvariantSampling.Events

/-! Section 6. The same binary relation has easy and obstructing witnesses.
All ingredients here, including the dichotomy input, have concrete proofs. -/

open Filter MeasureTheory
noncomputable section
namespace InvariantSampling.Binary

/-- Every third bit is data. The remaining two bits guarantee recurrence. -/
def pad (x : ℕ → Bool) : Space := by
  refine ⟨fun n => if n % 3 = 0 then x (n / 3) else decide (n % 3 = 1), ?_⟩
  intro b
  rw [frequently_atTop]
  intro N
  cases b
  · refine ⟨3 * N + 2, by omega, ?_⟩
    simp [Nat.add_mod]
  · refine ⟨3 * N + 1, by omega, ?_⟩
    simp [Nat.add_mod]

lemma pad_at (x : ℕ → Bool) (n : ℕ) : (pad x).val (3*n) = x n := by
  simp [pad]

theorem dichotomy : Menus.GlimmEffros E := by
  intro _
  refine ⟨pad, ?_, ?_, ?_⟩
  · apply Measurable.subtype_mk
    refine measurable_pi_iff.mpr fun n => ?_
    by_cases hn : n % 3 = 0
    · simp only [hn, ↓reduceIte]
      exact measurable_pi_apply _
    · simp only [hn, ↓reduceIte]
      exact measurable_const
  · intro x y e
    funext n
    rw [← pad_at x n, ← pad_at y n, e]
  · intro x y
    constructor
    · intro h
      obtain ⟨N, hN⟩ := eventually_atTop.mp h
      filter_upwards [eventually_ge_atTop N] with n hn
      simpa only [pad_at] using hN (3*n) (by omega)
    · intro h
      obtain ⟨N, hN⟩ := eventually_atTop.mp h
      refine eventually_atTop.mpr ⟨3*N, fun n hn => ?_⟩
      simp only [pad, hN (n/3) (by omega)]

/-- Here we supply the actual n-th-one delays, without a dichotomy input. -/
theorem hard_rows :
    ∃ p : Rows E, Witness p ∧ ∀ L : Loss, ¬ RandomSuccess p L :=
  obstructing_witness enumeration ⟨easyRows, easyRows_witness⟩ ⟨u, measurable_u, no_bound⟩

def linearLoss : Loss := ⟨id, monotone_id, rfl, continuousAt_id, fun _ h => h⟩

theorem nonsmooth : ¬ Menus.Smooth E := by
  intro h
  obtain ⟨p, hp, bad⟩ := hard_rows
  exact bad linearLoss ⟨Unit, inferInstance, inferInstance, Measure.dirac (), inferInstance,
    smooth_success enumeration p linearLoss _ hp h⟩

theorem no_classifier : ¬ Classifiable E :=
  fun h => nonsmooth ((smooth_iff dichotomy).mp h)

theorem no_menus (k : ℕ → ℕ) (hk : ∀ n, 0 < k n) : ¬ Menus.MenusWork E k :=
  fun h => nonsmooth (Menus.theoremB_31 (T := enumeration.T)
    ⟨enumeration.meas, enumeration.covers⟩ dichotomy hk h)

/-- Dropping “every” in Theorem C gives a false criterion, even for all losses. -/
theorem one_witness_is_insufficient :
    (∃ r : Rows E, Witness r ∧ ∀ L : Loss, RandomSuccess r L) ∧ ¬ Classifiable E :=
  ⟨⟨easyRows, easyRows_witness, fun L => ⟨Unit, inferInstance, inferInstance,
    Measure.dirac (), inferInstance, _, easyRows_success L (Measure.dirac ())⟩⟩, no_classifier⟩

end InvariantSampling.Binary
