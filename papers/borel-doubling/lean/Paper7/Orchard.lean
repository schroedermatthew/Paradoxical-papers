import Paper7.OrchardRoot

/-! # Paper 7 §13.2. Simultaneous realization of type-dependent tests -/

open Paper7.Threshold

namespace Paper7.TreeGame

/-- The prescribed response may vary with both the interior word and
the color of the reserved edge. A single realization covers the whole
interior and passes the test on the distinguished outlet of each word
of height zero. -/
theorem orchard {n : ℕ} [NeZero n] (hn : 2 ≤ n) (p : EdgeField n)
    (hp : ∀ i, Measurable (p i))
    (hb : ∃ B : ℤ, 0 ≤ B ∧ ∀ i x, -B ≤ p i x ∧ p i x ≤ B)
    (hd : ∀ x, 0 ≤ div p x) (R : List Bool → Palette n → X n → Prop)
    (resp : ∀ w i, ∃ f : Stream → Stream, Causal f ∧
      ∀ a, let y := head i a (f a)
           p i y ≤ 0 ∧ (p i y = 0 → R w i y)) :
    Nonempty (Orchard n p R) := by
  obtain ⟨P⟩ := Port.templates hn
  obtain ⟨A⟩ := Orchard.complete P p R hn resp
  exact Orchard.realize A hn hp hb hd

end Paper7.TreeGame
