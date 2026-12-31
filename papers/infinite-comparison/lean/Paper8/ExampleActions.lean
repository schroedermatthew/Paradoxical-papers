import Paper8.ExampleActs

/-! §§10.1 and 11 on a concrete compact metrizable first factor.
The affirmative conclusions do not require any dynamical assumptions. -/

open Paper8.Rotate
noncomputable section
namespace Paper8.Plane

abbrev Regular := Wreath Z Q Q
abbrev πReg := label (MonoidHom.id Q) Q

theorem regular_example (t : ℝ) (ht : Irrational t) :
    let _ := action Ends.Space Q (t : Rotate.Circle) (MonoidHom.id Q)
    Properties Regular (K Q) ∧
    ∀ (c : Rotate.Circle) (ℓ : ℝ), 0 < ℓ →
      mπ πReg {y : K Q | y.2 1 ∈ Metric.ball c (ℓ/2)} = ⌊1/ℓ⌋₊ + 1 := by
  let : Countable Q := distinct.countable
  exact ⟨small_properties Q (fun q h => by simpa only [smul_eq_mul,mul_one] using h 1) t ht,
    fun c _ hl => arc_formula Q Ends.Space Ends.minimal t ht c hl⟩

/-- Proposition 10. Two concrete actions on the same space, both
minimal, topologically free, amenable, without invariant probability
and with comparison. Their label multiplicities behave oppositely. -/
theorem proposition10 (t : ℝ) (ht : Irrational t) :
    let _ := smallAction Ends.Space (t : Rotate.Circle)
    let _ := fullAction Ends.Space (t : Rotate.Circle)
    Properties H (K V) ∧ Properties Γ₀ (K V) ∧
      (∀ r : ℕ, ∃ O : Set (K V), IsOpen O ∧ O.Nonempty ∧ r < mπ πH O) ∧
      (∀ O : Set (K V), IsOpen O → O.Nonempty → mπ π₀ O = 1) :=
  ⟨small_properties V linear_faith t ht,full_properties t ht,
    proposition10_labels Ends.minimal t ht⟩

end Paper8.Plane
